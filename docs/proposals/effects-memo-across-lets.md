# Reusing the effects pre-pass's answers across a `let` (SW-7126)

Status: implemented, 16 Dec 2026 (SW-7126; measurements in
docs/performance/log.md). An implementation choice: no answer changes, so
nothing here is user-visible and no decision is Matt's. As built: a
context keeps up to two chains (from a walk in the context before, and
the oldest chain, so a `let` whose value is a block of its own doesn't
break the outer block's); the entries past a `let` are kept only for the
walks a later context can still use (a block whose bindings are never
inert would otherwise keep a square of them), and only when recorded
while the walk's own scope is the innermost; the bound on steps per `let`
in the test is 20 (about 11 to 16 measured).

## The problem

Checking a block `let x1 := v1; let x2 := v2; …; e` asks the effects
pre-pass ([`may_perform_at`], `crates/elab/src/effects.rs:2634`) about the
rest of the block at every `let`: `check_special` → `performing_special`
(`crates/elab/src/check.rs:8951`, `:9052`) asks about the body `R_k` in
`Γ_k = Γ, x1, …, xk`, and the walk (`walk_from`, `effects.rs:2649`) goes
through every later `let` (`:2714`). The memo
(`crates/elab/src/performs_memo.rs`) keys an answer by the expression's
address, the context's identity and three flags (`Key`, `:46`; `key`,
`:136`). Every `bind` makes a fresh identity (`check.rs:859`, `:1065`), so
`R_{k+1}`, walked as part of `R_k` in `Γ_k`, is walked again in `Γ_{k+1}`:
N²/2 steps, about 84% of a 3,000-`let` block's 2.3 s after SW-2021, which
stopped the memo recording past a `let` only to save memory.

## What an answer depends on

Within a declaration (the memo's lifetime) a walk of `e` in `Γ` reads:

1. **The syntax of `e`**, except lambda bodies and parts passed to a place
   of computation type. Its address is the key.
2. **What each name the walk reads resolves to**, and only through three
   routes: `head_type` (`effects.rs:3102`: `cx.local`, then `cx.lookup`'s
   type, then the global table), `defaults::of_name` (`defaults.rs:850`,
   the same three), and the receiver of a field
   (`dot::helper`/`receiver_type`/`target_place`, `dot.rs:1037`, `:2993`,
   `:2952`), which reads the receiver's *type* and the dot tables. A
   variable's type matters only as `performs_after` reads it (does it reach
   a computation type after so many explicit arguments) and as
   `call_param_types` reads it (`effects.rs:2447`: which parameters are of
   computation type).
3. **The local definitions in scope** (`cx.local`, including the
   recursive-call stand-in), through the same routes.
4. **The expected type**, only for list, tuple and record literals and
   interpolations; the memo already doesn't key those (`depends_on_expected`).
5. **Metavariable solutions**, covered by the stamp (`Entry.metas/trail`,
   `holds`), and the abilities, `recursion` and `bare_rows_pure`, in the key.

6. **The names bound inside `e`** whose types are read off
   (`bound_names.rs`, since SW-8531), which may have been read through a name
   bound before `e`: a read of one is a read of those too (SW-8701).

Nothing else in the context is read: not other variables' types, not the
context's length (`performs_after` uses `cx.level()` only to name fresh
variables).

## Why "the expression doesn't mention x" isn't enough

Reusing an answer from `Γ` in `Γ, x : T` when `e` doesn't mention `x` is
sound (route 2 never reads `x`; `bind` shadows only names equal to `x`),
but it doesn't help: the rest of a block almost always mentions the name
just bound. In both probes (`l`: each `let` reads the one before; `u`: the
last line reads them all) `R_{k+1}` mentions `x_{k+1}`. A key of "the free
names and what each resolves to" fails for the same reason, and would keep
a name set per entry: O(N²) memory again.

What does hold: in `Γ_k`, the walk of `R_{k+1}` read `x_{k+1}` and found
nothing (no local, no variable, no global: `HeadType::Other`, no
defaults), and judged that call not to perform. In `Γ_{k+1}`, `x_{k+1}` is
a variable of type `Nat`: `HeadType::Typed(Nat)`, and `performs_after`
gives the same `false`, `call_param_types` gives no computation-type
parameter, `of_name` gives `None` (`lookup` finds it). So the binding
changes nothing the walk decides.

## The change: reuse across inert bindings

**Definition.** A binding `x : T` is *inert* for a recorded walk `W` when

- (a) every read of `x` in `W`'s part of the walk was a head read
  (`head_type` or `of_name`) that found nothing: no local definition, no
  variable, no global; no read of `x` was a receiver's or any other; and
- (b) `T`, forced, is rigid and not a function or computation type: a
  data type for which `comp_parts_at` is `None` (`Nat`, `List a`,
  records), a sort, or a rigid variable. Not an unsolved metavariable: a
  later solution could make it a function, and the stamp only covers
  metavariables older than `W`.

**Claim.** If `Γ'` extends `Γ` by plain binds only (no local definitions,
no narrowing), each inert for `W`, then walking `e` in `Γ'` makes the same
decisions as `W` did in `Γ`: names other than the new ones resolve the same
way; each read of a new name took the `Other`/`None` branch in `Γ`, and in
`Γ'` takes `Typed(T)`, which by (b) gives `false` in `performs_after`
(with any `reached` count) and only non-computation parameter types in
`call_param_types` (`pi_slots` of a non-function is empty), the same as
`Other`.

**Mechanism** (all in `performs_memo.rs`, plus a hook in `Ctx`):

1. *A read log for spine walks.* While a walk records, `head_type` and
   `of_name` note `(name, Head, found)` and `Ctx::lookup`/`Ctx::local`
   note `(name, Other)` for any other caller (a flag on the memo says
   which). The memo keeps, per recording walk, a map from name to the last
   log position where the name was read sensitively (found, or not a head
   read). The log and map live as long as the walk's entries (the
   enclosing `Scope`).
2. *Record the spine.* The loop's `let` case (`effects.rs:2714`) keeps the
   SW-2021 rule for values (a later `let`'s value is not recorded: it's
   asked again in its own context, once, so that's linear) but records the
   spine: each `R_j` the loop reaches gets an entry with its log start
   `s_j`. N entries per block, not N².
3. *A chain state per context.* `Ctx` keeps, beside its identity, the
   identity before its last `bind` and that binding's name (anything else
   that changes identity clears them). When `known` misses on
   `(R, Γ_j)`, the memo computes `Γ_j`'s state from `Γ_{j-1}`'s, which it
   computed at the previous `let`'s question: `(base identity, recording
   walk, M)`, with `M` the largest sensitive position of any name bound
   since the base, or "broken" if a binding isn't inert by (b). O(1) per
   `let`. Then `(R, base)` is looked up, and its answer reused if its
   stamp holds and `M < s_R`.
4. *Walks with a hit.* A walk that itself took any memo hit (whose reads
   are in another walk's log) still records its spine entries, but a later
   context's chain reuses only those recorded after the walk's last hit
   (`Reads.last_hit`, `Chain.after`). That's sound because an entry's part
   starts at its `at` (the key is noted after the reads before it and
   before the reads of its own part), so an entry whose part contains a
   hit is never reused. Entries before the last hit stay usable only by
   exact key, as today.

**Cases that must still miss:** a later `let` that binds a function or an
effectful value (`let f := print; f "x"`); one whose name is a global or an
outer local the walk resolved (`let log := 3; …; log` with a global
`log`): a found read; a name used as a receiver (`let p := printer; p.say`,
where the method performs); a name shadowing a function with parameter
defaults; a type that is an unsolved metavariable; a `where`/local
definition between the two contexts; a walk with a memo hit inside.

## How a mistake would show

`STITCHWORT_SHADOW_MEMO=1` works out every answer found in the memo again
without it and panics on a difference (`effects.rs`, the `known` branch of
`walk_from`). The reuse in step 3 returns through that same branch, so the
shadow mode checks every reused answer with no change. The lane runs the new
tests and the effects examples it touches with the variable set; the
verifier and Overmind's runs cover the rest.

## Tests

- **Linearity:** beside `nesting::a_long_block_does_no_scans_of_its_names`
  (`crates/driver/tests/elaboration/nesting.rs:611`), a `work_counts`
  counter of `walk_from` loop steps; for the `l` and `u` blocks of 1,000
  and 2,000 `let`s, the 2,000 count is under 2.5× the 1,000 one (today
  about 4×), and under 10 steps per `let`. Fails before the change.
- **Must still miss**, each run with and without the shadow mode: one small
  program per case above whose elaboration differs if a stale answer were
  used (a block that must run as a computation because a later `let`
  bound an effectful function or method; one that must not, because a
  local shadows an effectful global).

## What it should do

Estimated from the profile: the pre-pass's ~84% of l3000's 2.3 s becomes
linear, so l3000 from 2.3 s to about 0.4 s and l2000 from 1.0 s to about
0.2 s; peak memory unchanged or lower. Steps, terms and hashes unchanged.

## Alternatives

- **Treat a name bound by a walked-past `let` as unknown** (the walk
  carries the names it has passed). Simpler reads, but it changes answers
  where a later `let` shadows a global or an outer name the walk consults
  today, which can change whether a block runs as a computation: a
  user-visible change, Matt's decision, and it still needs (b) for the
  reuse. Not recommended.
- **Restructure the `let` check** so the elaborator asks once per block and
  passes "pure unless a new binding matters" down. It needs exactly the
  inertness test above, kept in `check.rs` instead of the memo, and the
  question is asked from several places (`performing_special`,
  `pure_first`, computation mode). Same soundness argument, more code
  paths: no gain.
- **Leave it.** l3000 is 2.3 s; real code rarely has blocks over a few
  hundred lines (l500 is 61 ms). The ticket is `impact:low`; this note
  makes the change cheap to judge, not urgent.

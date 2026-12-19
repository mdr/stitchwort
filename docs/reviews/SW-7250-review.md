# SW-7250 review: handler removal, stage 1 (lanes 1 to 3)

Code review of `git diff main...lane/SW-7250` at e719e36fd9 (Opus paper
lane, 19 Dec 2026). Read: `crates/rt/src/direct/handlers.rs` in full,
`crates/rt/src/slots.rs`, the `direct.rs`, `ir.rs`, `prims.rs`, `wire.rs`,
`lower.rs` and `n1.rs` hunks, `crates/native/tests/it/handler_direct.rs`,
and the later passes (`sums`, `trmc`, `dead_params`, `reuse`) and
`validate.rs` where the pass depends on them. Two small probes were run
with the worktree's release binary (both agree with the pass on and off);
no tests were run.

## Verdict: merge after one fix

**Fix before merging:** finding 1 (stale knowledge across handle sites in
one body), a two-line change plus a test. It can silently change a
result, and it's cheap to close. Everything else is perf, robustness or
tests, and can follow as tickets.

## Findings, ranked

### 1. Knowledge about slots leaks from one handle site to the next in the same body (wrong result)

`handlers.rs:1045-1067` (`rewrite_sites`) makes one `T` per body and
reuses it for every handle site in that body. `T::known` (slots holding a
closure or a computation to read through) and `T::consts` (slots holding a
fieldless constructor) are never cleared between sites; `T::site`
(1387-1407) doesn't clear them either.

Inside a site, the maps are sound: `T::comp` sees every binder on the
path from the site's computation `c` to any computation position (let
chains at 1529-1556, arm fields at 1596-1599, and inlined frames are
fresh), and `validate`'s rule (a slot isn't bound again while in scope)
means a moved expression's free slots aren't rebound on the way. But a
slot bound *outside* `c` is never seen by `T`, and the lowerer reuses slot
numbers across sibling scopes (`lower.rs`, `Frame::next`: "reused by
sibling scopes"). So a slot that site 1's `c` bound internally can be the
same number as a variable that site 2's `c` reads from outside:

- Sequential sites. The probe `run2` below lowers to `let v2 =
  RunPure(FoldStateComp(…, c1)); let v3 = apply v2(0); let v4 = …; let v5
  = RunPure(FoldStateComp(…, c2)); …`. `c1` is lowered before `v2` takes
  its slot, so any `let` inside `c1` takes slots 2, 3, 4…, the numbers of
  `v3` and `v4`, which `c2` reads (here `c2` passes `v4`, a function
  chosen at run time, to `List.find`; in `a.sw` a lambda in `c2` captures
  `v4`, an `Option`).
- Sibling arms: `match m { A => <site 1, c binds slot k> ; B => let k =
  …; <site 2, c reads k> }`.

What then goes wrong in site 2:

- `known[k]` stale, holding a closure: `T::closure(Local k)` (1283) returns
  site 1's closure, and `T::comp`'s `Apply` arm (1621-1637) or `T::bind`
  (1682-1713) **inlines the wrong lambda** in place of applying the value
  in `k`.
- `known[k]` stale, holding a computation (`apply f(x)`, a `Comp`
  constructor, a `bind`): `Expr::Local(x) if self.known.contains_key(x)`
  (1565) **runs site 1's computation** in place of the one in `k`.
- `consts[k]` stale: a `match` on `k` in a computation position **takes the
  wrong arm at compile time** (1582-1590), or `twin_called`/`outlined`
  (1945-1957, 1927-1936) pick a twin specialised for a constructor `k`
  doesn't hold (the twin then folds its own `match` on that parameter the
  wrong way). It needs the same type, which sibling code over one type
  (two `Option`s, two parser states) easily has.

I didn't get a program to trigger it in the time: in both probes the
optimiser had folded `c1`'s lets away (`c1`'s `List.find` is a call, whose
twin has a `T` of its own). It needs a `let` that survives the optimiser
in `c1`'s own computation positions: a constant that isn't propagated, a
closure or `apply` read once (the read-through shape this branch adds for
`List.find`, once a row-generic helper is inlined into `c1`), plus a read
of the same slot number in `c2`. Functions running two parsers, or one
parser on two inputs, are the likely place. The mechanism is certain from
the code; the trigger isn't yet demonstrated.

**Fix:** at the top of `T::site`, or before `t.site(c, s0)` in
`rewrite_sites`, `self.known.clear(); self.consts.clear();`. Nothing is
lost: nothing outside `c` was ever learned legitimately.
**Test:** easiest as an IR-level unit test in `handlers.rs` (build the
`Program` by hand: a `match` on a parameter, arm A a site whose `c` binds
slot k to `Closure(λa)` read once in computation position, arm B `let k =
<parameter function>` and a site that applies `k`; run on the machine with
the pass on and off). A source-level test needs the IR shape above and is
fragile against optimiser changes.

### 2. A read-through value can be evaluated more often than before (perf, not results)

`handlers.rs:1536-1538`. A copy `let x = Local(y)` inherits `known[y]` with
no `live_uses(b, x) == 1` check, and `inline`/`bind` (`learn`, 1264-1280)
copy knowledge into capture slots whatever the lambda does with them. So
`let y = apply f(a); let x = y; …` with `x` run twice, or a captured read
-once value that the inlined lambda reads twice or runs in a continuation
called repeatedly, evaluates `apply f(a)` once per read instead of once.
Also, `live_uses` skips the untaken arms of every `match` on a known
constant, including matches in value positions that `T` leaves as they
are; the `let` is then kept (`mentions` sees the other read) *and* the
value is translated at the computation read, so it is computed twice.

Results can't change: at this point in the pipeline the IR is pure and
total. `handlers::apply` runs first in `direct::apply`, before the
`Delay` twins exist, so no `%tick()` or `[direct]` call can be moved,
duplicated or dropped; partial code is a `Delay` value until the runner
steps it; a consuming array operation copies when its array is still
read later, which the moved read guarantees. What changes is step,
allocation and copy counts, and occasionally where a resource limit is
hit (accepted elsewhere). Worth a ticket only if a profile shows it:
require `live_uses == 1` for copies too, and don't count reads under
`learn`ed captures as one.

On question 1 of the brief more broadly: moving out of a loop isn't
possible (the IR has none; recursion is calls, and knowledge never crosses
into a twin, whose `T` starts empty), moving into a branch only drops
evaluations, and the order of evaluation is unobservable in pure IR. The
constant read-through (1573-1581) is safe for the same reasons; `only_built`
allows `%EffectBind`, which can apply its continuation when built, so the
doc's "calling nothing" is not quite true (perf only, and the constant's
own cache is lost, also perf).

### 3. `STITCHWORT_DIRECT=0` and `with_switch(false)` also turn off the Delay twins (testing)

`direct.rs:118-121` returns before the partial-as-recursion pass too, so
every "pass off" comparison in `handler_direct.rs` is handler removal *and*
SW-7245's twins against neither. The doc says so ("turns the whole pass
off"), but a regression in either is attributed to both, and nothing
compares handler removal alone. Suggest a separate switch (or move the
check into `handlers::apply` and keep `STITCHWORT_DIRECT=0` for both).
Similarly `slots::apply` runs whatever the switches say and on every body
over 100 slots, not just twins: a pass-off run still has compacted slots.

### 4. `entry` slices without a bound check (robustness)

`handlers.rs:313-316`: `&index[..functions]` panics if the index's first
eight digits exceed its length. The index is only ever made by
`finish_tables`, so this can't happen today; use `index.get(..functions)?`
so a malformed or stale index is `NoEntry`, like every other miss in that
function.

### 5. Compile time is quadratic in a body's let chains (perf)

`live_uses` (1318) walks the rest of the body for every `let` of a movable
value, `with_used_lets` and the let-chain re-wrap call `mentions` on the
growing body for every binding, and `size`/`fits` walk lambda bodies on
every inline. A body of n lets is O(n²) per twin. Bounded in practice by
the budget and `MAX_DEPTH` for twins, but not for a large original body
with a handle site (`rewrite_sites` starts from the whole body, 1053).
Measure on the largest AoC day before worrying.

### 6. The size budget counts the whole enclosing body at a site (perf)

`rewrite_sites` starts `T::size` at the size of the whole body (1053) and
carries it across sites, so in a large function (`main`, a day's `solve`)
every continuation at a handle site is outlined from the start. Not wrong
(a body is one native function), but different from twins, which start at
their own size. Fine to leave; note it in `BUDGET`'s doc.

## What I checked and found sound

- **Scope (D4116).** `classify` (698-730): Abort is "mentions neither `k`
  nor `jump`"; Tail is "never `k`, and every path ends in `jump(v, s′)`
  with `jump` nowhere else". Resuming twice (`let _ = jump…; jump…`: the
  `let` value mentions `jump`), on some paths only (an arm that isn't a
  jump or `Unreachable`), inside a lambda (a closure capturing `jump` is
  neither a jump nor a `let`/`match`), or passing `jump`/`k` to a call all
  give `None`, and one `None` disqualifies the whole handler (`qualifies`,
  619). A handler that escapes isn't a site: `site` (569-603) needs `let h
  = fold; apply h(s0)` with the `let`'s body exactly that apply, or the
  fold applied directly. Dispatches with bound clauses capture, and
  `site` requires both lambdas to capture nothing. The closed row's end
  (the `R` arm that isn't a further `Plus` match) is unreachable under
  `RunPure`, and `operation` reaching it falls back (its body captures `k`,
  so `classify` is `None`).
- **Transparent inner handlers** (1796-1873): inner clauses are either
  forwarded unchanged (`forwards_same`, from the runtime's own table) or
  catch an operation that is Abort in the outer convention without
  reading `k`; the row must be the one ability. With that, `T_outer` of the
  inner computation, then a match, is the same semantics, including for
  residual folds inside, which raise outer-Abort operations as `Raised`.
- **Handler state.** Every twin call passes the state current at that
  point: `Call(twin, args ++ [s])` (1517-1524), outlined continuations get
  the `s1` bound by the `Done` they follow (1697), direct entries get `s`
  (2063), inner clauses `s2`, the inner return clause `s1`.
- **Entry tables.** Lambdas come from `closures` (unique, sorted), functions
  from `fun_values` (sorted, deduplicated), so `finish_tables`' padding is
  right; the index's two parts agree with `entry`'s offsets (closure part
  `8 + l*4` within `index[..functions]`, function part `functions + g*4`
  within the whole). Out of range, `----`, a partial application, a native,
  a lambda added later (the residual lambdas, ids past the index) or a
  table with no direct twins (a fieldless constructor, so `Value::Tag`) are
  all `NoEntry` and the fallback. Table twins are always the unspecialised
  `Of::Lambda(l, [])`/`Of::Fun(g, [])`, so a closure's captures never meet
  a twin's constants; specialised twins are only called from the site that
  saw the constants (subject to finding 1). Twins of lambdas that may return
  a value are only entered where typing makes the result a computation.
- **No renumbering after `direct`.** `sums` and `trmc` keep each function's
  signature and add twins at the end; `reuse` appends its copies
  (`reuse.rs:189`); `dead_params` only replaces arguments with `Erased`,
  and a capture it erases is one the lambda, and so its twin, never reads.
  Lambda ids and closure layout are untouched, and native code shares the
  layout (`DirectEntry` goes through `prims::eval`).
- **Every twin id is filled** (`twin_of` pushes a todo, `table` a pending
  entry), so the `expect` at 478 can't fire.
- **Slot compaction** (`slots.rs`). A binder takes the lowest slot no
  variable in scope holds, the binder's value is walked before its slot is
  taken (the lowerer already lets a `let` inside a value share the slot),
  match fields are bound per arm, parameters keep their slots, and the
  reuse token is a parameter. So two variables in scope at once never
  share a slot, which is `validate`'s rule and the lowerer's existing
  discipline, and what the bytecode compiler, borrow analysis and reuse
  already handle. There are no join points or back-edges in the IR; a
  value used inside a lambda is a capture, read at closure creation; tail
  calls end the frame. A `let` can't rebind a parameter (`validate`
  rejects it), so `held` can't overflow.

## Tests: what's missing

The suite (`crates/native/tests/it/handler_direct.rs`) is good on the main
axis: every case runs pass off, on with entries off and on with entries
on, on the machine and natively, against the reference runner. Missing:

1. Two handle sites in one body, sequential and in sibling arms, with
   reused slot numbers (finding 1). IR-level, as above.
2. A function value with no entry at run time, with entries on: a partial
   application (`runAll [addThen 3]`, `addThen` taking two parameters), and
   a closure of a lambda whose twin isn't wholly direct. Today the
   `NoEntry` arm only runs with entries off.
3. A closure with captures reaching its entry (the `Pap` of the twin and
   the captures): `each xs (x => Counter.bump (x + y))` with `y` from
   outside. The parser test probably covers it; an explicit case would pin
   it.
4. A handler for a row of two abilities (the `R`-arm recursion in
   `clauses_of`, `clauses_of_mut` and the abort-only dispatch), with an
   Abort clause in the second ability.
5. Unit tests for `entry` (each miss above, and a hit in each part) and
   `forwards_same` (a record per field shape); both parse text by hand.
6. An end-to-end check that compaction changes nothing for an ordinary
   (non-twin) body over 100 slots, with a value nested in a `let`'s value
   and in sibling call arguments. The two unit tests check the numbering,
   not the bytecode's behaviour.
7. Negative cases for scope: a clause that resumes inside a lambda, and
   one that resumes twice, each asserting no twins (`twinned = false`), as
   `a_clause_that_resumes_on_some_paths_keeps_todays_path` does for one
   path.

## Style nits

- `handlers.rs:23-28` and 55-61 say the IR is "pure and total"; say why
  that holds here (the pass runs before `Delay` twins and `%tick()`
  exist), since the next reader will wonder about SW-7245.
- `only_built`'s doc (834-835): "calling nothing" isn't true of
  `%EffectBind`.
- `ENTRY`/`NO_ENTRY` are `pub` and `DONE`/`RAISED` aren't; `entry`'s doc
  says "four hex digits per lambda by its number", which reads as if every
  lambda had a slot; "up to the last listed one" would be exact.
- `make_lambda_twin` (1208) maps a local `x ≥ p` to `state + 1 + x`, which
  leaves `p` unused slots; harmless after compaction, but `state + 1 + x -
  p` is the tight form.
- A twin of `l` at `make_lambda_twin` names itself by the first global
  that makes a closure of `l` (`closures`, a `HashMap` then sorted by
  lambda): stable, but profiles of a lambda made in several places show
  only one of them.

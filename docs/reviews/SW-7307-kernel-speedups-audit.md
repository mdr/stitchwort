# SW-7307: the kernel evaluator's speed-ups of 10 to 19 December, audited together

Fable, 19 Dec 2026. Read on `main` at `94534ed6ab` (`crates/core` last changed
by `f8093babbb`): `crates/core/src/value.rs`, `row_shortcut.rs`, `check.rs`,
`nat_add.rs`, `step.rs`, `docs/core.md`, and each change's own review
(SW-6505, SW-7230, SW-7233, SW-7236, SW-7254, SW-7101, SW-7116, SW-7128).
Probes run with main's release binary (built 19 Dec 08:31, after core's last
change at 07:02). A paper lane: no builds, no test suites.

## Verdict: clean

I found no input the kernel accepts that it shouldn't, and no disagreement
between the evaluators. Each combination below is kept sound by an invariant
that the code enforces (by ownership, by a borrow, or by a check at
registration), not only by convention. In the probes, 21 true theorems were accepted and 13 false
declarations refused, and three runners
(`run`, `run --reference`, `run --machine`) printed the same output on
programs built to mix the changes.

No finding of severity. Three notes at the end (N1 to N3) are robustness and
test suggestions, none urgent, and one elaborator observation outside the
audit (O1).

## The interactions, with the invariant for each

### 1. One-call evaluation, the environment freed early, and the kept free-variable record

*Worry: a record that points at an environment freed or replaced.*

There is no such record. `FREE_VARIABLES` (`value.rs`, `kept_free_variables`)
is keyed by the address of a closure's **body** (`Rc<Term>`), not of its
environment, and each entry holds a `Weak<Term>`, so the allocation behind a
key can't be freed and reused while the entry exists. Terms behind an `Rc`
are never changed. Nothing in it mentions an `Env`. Freeing an environment
earlier (`Frame::DefCallLast` holds none; `def_call_args` moves `call.env`
into `Control::Eval`) changes only reference counts.

Reference counts are read in the evaluator and checker only to choose between
reusing and copying, or whether to remember: `Shared::into_unique`,
`Spine::push`/`set_arg` (`Rc::make_mut`), `Spine::shared_key` and
`Values::is_shared` (the `Rebuild` memo in `check.rs`), `env_metrics`. No
environment is ever updated in place: `Env` has no `&mut` access to its
values (`extend` builds a new allocation; the one `Rc::get_mut` on values is
`take_apart`, freeing). So an environment that is now uniquely owned while an
argument is evaluated behaves as a shared one did.

**Invariant:** environments are immutable once built, and every table keyed
by an address keeps that allocation alive (inventory in section 6).
**Enforced by:** `Env`'s API (SW-7116), `Weak<Term>` in the record (SW-7115).

### 2. One-call evaluation with early-taken arguments (SW-6505, SW-7236, SW-7254) against the nested applications

Read again as one piece, since three changes now make up `def_call`:

- **Which calls.** `def_call` takes a term whose applications (through `Loc`
  and `Ann` only) end in a `Def`, with 2 to `min(arity, 8)` arguments, and
  declines exactly the heads that `quick_def`/`eval_step` evaluate to
  something other than the bare neutral: an erased proof, an arity-0
  definition (declined by `count > arity`), and an assumption without a
  visible body. `erased_arg` (the one-application rule) walks through the
  same two wrappers and counts the same index, so the erased-parameter test
  agrees position by position.
- **Nothing happens short of the arity.** Every arm of `unfold_now` either
  ignores the length (hidden, frozen, erased proof) or tests it against the
  arity: `erases_result`, `float::run`, natives (`op.arity() ==
  spine.len()`), `case_tree` (`def.arity == spine.len()`), and through it
  `folds_mul` and `row_shortcut`. `apply_step` on a neutral definition is
  "push, then `Control::Unfold`" and nothing else. So one `Unfold` at the
  full spine equals the chain of them.
- **Order.** `quick` cannot fail, takes no step and reads only the
  environment (immutable) and the machine's modes (bracketed outside a run).
  So taking the trailing quick arguments before argument `k` is evaluated
  gives the values they'd have after. Non-quick arguments are still
  evaluated strictly left to right: `rest_ready` allows the early take only
  when nothing after `k` is evaluated at all.
- **The placeholder.** `DefCallLast`'s spine holds `erased()` at index `k`
  until `resume` overwrites it. Nothing reads pending frames: the effect
  machinery (`step.rs`) captures its own `Frame` type, built from values,
  never the evaluator's stack, so a handler that resumes twice re-runs
  nothing that holds a half-built spine. Probe `C.sw` resumes inside every
  argument position of one call (`c1`, `c4`, `c5`).
- **Over the cap and over the arity.** Nine arguments: the outer application
  declines and takes the old `AppArg`/`AppErased` path around an
  eight-argument one-call (which stays neutral). More arguments than the
  arity: the outer applications decline until the count is the arity.
  Probes `r3`, `s2`, `r6`, `r7`, `r9`.

**Invariant:** the spine handed to the single `Control::Unfold` is, element
for element, the one the last nested application would hand over, at the
same modes. **Enforced by:** the walk in `def_call`/`def_call_arg` over one
immutable `Rc<Term>`; natives' arity checked at registration
(`native.rs` `register_shaped`, `float.rs` `register_def`);
`is_quick_agrees_with_quick_on_every_term_form` (unit test).

### 3. The pure-row shortcut with one-call evaluation, partial and over-application, erasure and forcing

- **Argument counts.** `row_shortcut` is asked only from `case_tree`, which
  runs only at exactly the arity, after the hidden, frozen, erased, float
  and native tests and after the glue decision. Fewer arguments: neutral, as
  before. More: the call's result applied to the rest, as before. One-call
  evaluation feeds it the same spine (section 2).
- **Every row.** It fires only when the row is the constructor `Empty` with
  no fields and (for `bindDv`/`doneD`) the divergence is `Total`, both
  already constructors. Anything else (a variable, an unsolved or solved
  unknown, a glued call, the erased placeholder, `Ops …`, `MayDiverge`)
  declines, and the case tree runs and forces as before.
- **The unfolding it skips.** For `bindDv`/`doneD` the shortcut skips the
  inner call of `bindIn`/`doneIn`. That inner `unfold_now` could differ from
  "run the tree" in four ways: the definition is opaque and hidden, frozen
  (a proof), erased as a result, or glued. Not opaque or a proof: the pins'
  content hashes cover opacity (`hash.rs`, the `opaque` tag) and the body.
  Erased as a result: `erases_result` is a per-definition fact about the
  result's sort, and all four return data. Glued: gluing only delays; every
  reader forces to a non-call head, and `unfold_once` (the one reader that
  counts steps) is kept on the case tree (`shortcut = false`).
- **While erasing.** The tree's leaf `next computation` is an application of
  two variables; evaluated, it is `apply_step(next, comp, Explicit)` with no
  erased-argument test (the head is a variable). The shortcut calls the same
  `apply_step` with the same two values, including an erased `next`.
- **What it doesn't do:** `Control::Tree`'s `budget.enter_definition` (which
  definition a resource message names) and the frame that counts towards
  "recursed too deeply, unfolding …". Messages and counts only (D3447).

**Invariant:** where the shortcut fires, the pinned case trees take the
branch `Total`, then `Empty`, whose leaves are `next computation` and
`value`. **Enforced by:** `pins::check_def` and the arity check in
`row_shortcut::register`; `registry::check_shape` for the positions.

### 4. `DataArgs` compared by address

*Worry: "same address, so equal" used where a different address is then
taken as "different", or with an `Rc` reused or changed.*

- The address test appears in conversion once (`conv_step`'s `Data` arm:
  `a1.ptr_eq(a2)` answers "equal"; otherwise the arguments are walked) and
  in `identical`'s `same_layer` (a skip of the walk). In neither is "not the
  same address" an answer. The only tests of the form "same address or else
  …" on other types are the three stuck-call tests (`Frame::Unfolding`,
  `Frame::FieldOf`, `FoldAt::Ran`: `s2.ptr_eq(&spine)`), where the spine
  compared is the very one handed to the tree as its `stuck` call, so a
  stuck tree returns that allocation; a rebuilt equal call there is a real
  step of the definition, and was before these changes. `Spine::set_arg`
  runs only before the `Unfold`, so it can't disturb that identity.
- `DataArgs` has no `DerefMut`; `take` and `into_vec` move only for the last
  reference. So nothing reachable from a shared sequence changes.
- With one-call evaluation and the shared checker environment (SW-7101),
  more values are now the same allocation than before (a quick `Var`
  argument is a clone of the environment's value, and two evaluations
  between binds share one `Env`). That widens when the shortcut fires, never
  what it answers: a value against itself at one level in one evaluator
  state is equal by reflexivity. The one kind of value the walk would call
  different from itself is a handler's resumption, which exists only in a
  running program and never reaches `conv` from the checker; floats are
  compared as bits with NaN canonical (`float.rs`), so they are not such a
  case.
- The "different" memo (`TreeMemo::different`, `CallMemo`'s `Different`)
  finds a pair again only by `identical` or by the calls' own cells, so a
  wider "identical" can only find the *same* pair more often.

**Invariant:** an address comparison may only add the answer "equal", and
only for one allocation read twice at one level. **Enforced by:** the code
shape at each site (listed above); `conv_both` tests with the shortcuts off.

### 5. Glued calls, kept unfoldings and read-back after the shortcuts

A glued call's kept unfolding (`Unfolding::kept`) is the only mutable cell
inside a value, guarded by `Kept::fits` (epoch, glue, erasing, program,
kernel, transparency). None of the speed-ups adds a mode: the row shortcut
and one-call evaluation depend only on the spine and on modes already in
`Modes`. A call forced through the shortcut keeps the same forced value the
two tree steps would have ended at, since `force` runs to a non-call head
either way. The folded read-back decides by `matches_at_once`, which reads
case trees as terms and never goes through `case_tree`, so it is untouched.

### 6. Every table keyed by an address (checked because early freeing makes address reuse more likely)

| Table | Key | What keeps the key's allocation alive |
|---|---|---|
| `FREE_VARIABLES` (`value.rs`) | closure body | a `Weak<Term>` per entry |
| `ShapeCache` (`shape_hash`) | boxed value, fields, spine, closure (environment and body), term | `owners`, a clone of each |
| `CallMemo` (`conv`) | the two calls' unfolding cells | the two values, stored with the answer |
| `nat_add::Unread` | a sum's spine | `kept`, the values |
| `identical_within`'s `seen` | the two parts' locations | both sides are borrowed for the whole walk (`'v`) |
| `Rebuild`'s `fields` and `spines` (`check.rs`) | constructor fields, a variable's spine | the values rebuilt are slices borrowed by all five callers for the `Rebuild`'s life (see N2) |
| `Ctx::let_free` (`check.rs`) | a `let` body | a `Weak<Term>` |
| `check_levels`, `trace.rs` | several | test and trace only, over values held by the caller |

No table can meet a reused address. `Env::address` has two users
(`ShapeCache`, which owns the closure, and the trace), both within its
stated contract.

### 7. `case` under a `let` (SW-7128) with one-call evaluation

`def_call` looks through `Loc` and `Ann` only, so a `let` among the
applications makes it decline; a `Case` met by `eval_step` outside a tree is
evaluated as before, and admission still refuses such a body before it is
checked. No interaction.

### 8. The reference evaluator against the fast paths

`reference.rs` has none of these paths (no one-call, no row shortcut, no
address test) and calls nothing in `value.rs` that evaluates, so it remains
an independent check. By sections 2 to 4 the fast paths change no value and
only add "equal" for reflexive pairs, so there is no input where normal
forms differ; conversion can differ only where one side runs out of budget
(fewer steps on the fast path), which is the accepted D3447 residual.

## Probes

In `scratchpad/SW-7307/p/` (project `stitchwort.yaml`: `sources: [.]`), with
`/Users/agent/repos/mdr/stitchwort/target/release/stitchwort`, each under a
second:

| File | What it mixes | Command | Result |
|---|---|---|---|
| `A.sw` | 8 and 9 arguments; a non-quick argument first, middle, last and several; a proof parameter between data ones; a trailing lambda that reads the environment; partial application completed later; over-application of a function-valued result; pure `List.map` over all of these; stuck arguments | `check --no-cache A` | accepted: 12 theorems (`t1`-`t8`, `t10`, `s1`-`s3`) |
| | | `run`, `run --reference`, `run --machine` on `A.sw` | identical output, each line as computed by hand |
| `B.sw` | false twins: two arguments swapped across the non-quick one; two environments for the trailing lambda; map results differing at a leaf; types sharing their arguments (`P`) and differing at one leaf | `check --no-cache B` | all 8 refused (`E-REFL` ×4, `E-TYPE-MISMATCH` ×2, `E-UNIVERSE` ×2: `b5`/`b6` were refused earlier than I aimed, for the universe of a type-valued `pickT`) |
| `C.sw` | handlers that resume twice (`Choose`) and thread state (`Tick`) inside each argument position of one eight-argument call, nested both ways; `List.map` at a non-pure row; `Fail` in a later argument | `check --no-cache C`, then the three runners | accepted (4 theorems); identical output on the three runners, checked by hand (`c3`'s ticks left to right; `c4` shares the counter across branches, `c5` doesn't) |
| `D.sw` | a map of maps; a row-polymorphic helper at the pure row with stuck arguments; an opaque definition called with non-quick arguments | `check --no-cache D` | `g1`-`g5` accepted; `h1`-`h5` refused (`E-REFL`), including `sec (slow 1) 2 3 = 323` (the opaque body stays hidden through a one-call) |

The release binary has no switch for the shortcuts (`set_shortcuts_disabled`
is test-only), so with-and-without comparison stays with the core `it`
tests, which I did not run.

## Notes

**N1 (tests, low; Sonnet).** The probes above are not pinned anywhere. Worth
keeping as two example files: `A.sw` and `C.sw`'s definitions as a
`examples/run`-style program compared across runners, and `B.sw`/`D.sw`'s
false theorems as `examples/soundness/` files (one per theorem, the usual
shape). The handler-resumes-inside-an-argument cases (`c1`, `c4`, `c5`) are
the ones no existing test of `def_call` has.

**N2 (robustness, low; Sonnet).** `Rebuild` (`check.rs`) keys its two memos
by raw address and relies on a comment ("the values being rebuilt outlive
the substitution"). All five callers do pass slices that outlive it, but the
methods take `&Value` with no lifetime tied to the struct, so a future
caller passing a temporary would compile and could then meet a reused
address, giving a wrong value in a refined context. Tying the inputs to a
lifetime parameter of `Rebuild` (or keeping an owner per key, as
`ShapeCache` does) would make the compiler enforce it. Older than the
changes audited (SW-2481); listed because it is the only address-keyed table
whose guard is not in the types.

**N3 (doc, trivial; orchestrator).** `docs/core.md`'s account of the row
shortcut could say in one clause that a `bindDv`/`doneD` taken by the
shortcut doesn't enter `bindIn`/`doneIn`, so a resource message never names
them. No behaviour to change.

## Outside the audit

**O1 (elaborator, low).** `[[n], [m]].map (List.map (x => x + n))` is
refused with `E-TYPE-MISMATCH` ("this is a function, but the expected type
is `List _a`"): `List.map` given its function first isn't accepted as a
partial application. `xs => xs.map (…)` works. Possibly known; not a kernel
matter.

## Not done

- No tests or builds run (paper lane); in particular not the core `it`
  tests that compare the machine with the reference evaluator and with the
  shortcuts off.
- I did not re-derive SW-7101's `Slots` argument or SW-7233's freeing
  argument beyond checking that nothing in the later changes touches their
  premises.
- Budget-decided outcomes (a trial that used to run out and now finishes)
  were not probed; they are the accepted residual of D3447.

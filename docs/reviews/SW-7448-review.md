# Review of SW-7448: `0 + x` compared as `x`

22 Dec 2026, Fable, paper lane. Branch `lane/SW-7448`, commits 3761708949
and 3eb65ee243, read in full against `main` (merge base 0dffeeba54).

**Verdict: merge.** No fixes needed. Nothing here is Matt's: the change
accepts nothing new in the theory, refuses nothing it accepted, and leaves
the trusted rules (R1 to R4) as they were. Three small follow-ups below.

## What changed

`nat_add::zero_summand` (`crates/core/src/nat_add.rs:404-422`) returns `x`
for a value that is a glued call `Value::Call(id, [App m, App n], _)` with
`id` the definition R3 and R4 are bound to and `m` or `n` the value
`Value::Nat(0)`. The kernel's `conv_step` (`crates/core/src/value.rs:7174-7185`)
and the unifier's `unforced_rules` (`crates/elab/src/unify/structure.rs:49-58`)
push the pair `(x, other side)` in place of `(sum, other side)`.

## 1. Soundness: sound

- **The equation is a kernel rule on both sides.** `0 + x → x` is R1,
  `Nat.add`'s own first clause; `x + 0 → x` is R3, a kernel rule since
  SW-787 (`nat_add.rs:10-15`; `docs/core.md:436`; the evaluator applies it
  in `stuck_tree`, `value.rs:4674-4690`, and `nat_add::stuck`,
  `nat_add.rs:89-109`, under the one condition `nat_add_rule == Some(id)`,
  no mode). R3 fires in the evaluator only once the case tree is stuck on
  `x`; where `x` instead computes to a number or a `Succ`, `x + 0` computes
  by R2 to the same value (the R2/R3 critical pair, `nat_add.rs:462`, and
  the confluence argument at `nat_add.rs:45-56`). So `x + 0 ≡ x` for every
  `x`: stuck (variable, stuck case, opaque call), a number, a glued call,
  or another sum. The rules are untyped rewrites on the call's shape, so
  "Nat only up to conversion" doesn't matter: the arguments of a call of
  `Nat.add` are `Nat`s by typing, and nothing in the rule reads a type.
- **The binding is exact.** The head must be the `DefId` in
  `Builtins::nat_add_rule` (`nat_add.rs:408`), which `register` sets only
  for the definition bound as `Builtin::Add` with the pinned content hash,
  after checking `Nat.addZero` and `Nat.addSucc` have R3's and R4's types
  (`nat_add.rs:498-570`). A user's own `+` or `add` is another `DefId`
  (probe `shadow.sw`: `myAdd 0 (f n)` with `myAdd 0 n = Succ n` against
  `f n` is still `E-TYPE-MISMATCH`); a program can't define `Nat.add`
  (`E-STD-NAMESPACE`). A library with another `Nat.add` leaves
  `nat_add_rule` unset (`nat_add.rs:513-515`), so the shortcut is off
  there, including for `0 + x`, which is merely conservative. `*`, `-` and
  the other natives are other ids (probes `mul.sw`, `mul2.sw`: `0 * f n`
  against `f n`, `f n - 0` against `0 - f n`, still refused).
- **The zero is a literal.** `matches!(x, Value::Nat(k) if k.is_zero())`
  (`nat_add.rs:414`): nothing is forced or unfolded to find a zero, so a
  zero that only computes to 0 doesn't qualify (probe `zero2.sw`:
  `z + tower 7 3 % 7` with `def z := 0` still computes the tower; no
  verdict depends on it).
- **The shape is exact.** The spine must be exactly two applications
  (`nat_add.rs:411`), `Nat.add`'s arity, so a call with anything after it
  isn't touched.
- **Opaque and `unfolding` contexts.** `Nat.add` is not opaque, and a
  `Value::Call` is only made of a definition whose body is visible
  (docs/core.md, "Glued calls"); the rule looks at nothing but the head
  and the literal, so what is sealed inside `x` stays sealed (probes `o1`,
  `o2`, and `r4`: `0 + sec n = Succ n` with `sec` opaque is still
  `E-REFL`).
- **It never answers by itself.** Both callers return "go on" with the new
  pair on the work list; the verdict is that of comparing `x` with the
  other side. It terminates: each use removes one call.
- **Unknowns** (unifier only). `0 + ?m` and `?m + 0` are never glued calls
  (`lazy_native`, `value.rs:4870-4883`, glues only for a call in an
  argument), so `x` here is, or holds, a glued call; R1 and R3 hold for
  any later solution anyway. The rule sits after `meta_against_call`, so
  an unknown against the sum is still solved with the sum as written.

## 2. Completeness (D3688): nothing narrowed

Before, the sum was forced, which forces `x` and gives `x`'s value (R1's
native shortcut) or what R3 makes of it; then that value met the other
side. Now `x` itself meets the other side through the whole of `conv_step`
or `unify_step` from the start, which force `x` wherever its shape is
needed (`compare_lazily` for numbers, `value.rs:7234-7262`; `forced_rules`
in the unifier). So everything the old route found equal the new one does,
and it also finds `x` equal to the same call by its arguments without
forcing.

- The same-call check comes first (`value.rs:7160-7172`; the unifier's
  `calls_step` before `unify_step_rest`, `unify/calls.rs:249-262`): `0 + f
  a` against `0 + f b` compares arguments, and only if they differ resumes
  at `Stage::Folded` (`value.rs:7541-7542`), where the new rule (guarded by
  `from == Stage::Calls`) doesn't run: the two are compared by their
  unfoldings, as before.
- Probes, lane binary against main's (built 13:26:54, after main's last
  `crates` commit 2486aa5299 at 13:25:44; it has SW-7440, which the lane
  doesn't, and not SW-7448). `accept.sw` (17 definitions and theorems: `0
  + f 3` against `Succ 3`, `f 3 + 0` against `4` both ways, stuck `f n`
  both ways, `0 + f (g 5)` against `0 + f (g 7)`, nested zeros on both
  sides, `0 + f n + 1` against `Succ (f n + 0)`, through an implicit
  argument, by `byComputing`) checks on both. `more.sw` (opaque `x`,
  unknowns solved through the sum, `Nat.add` by name, `xs.length`, an
  indexed family's index, a hypothesis used at the other spelling) gives
  byte-identical output on both. `reject1-3.sw` and `rej4.sw` (`0 + f 3`
  as `Big 5`; `f n + 0` as `f m`; `0 + f n = Succ (f n)`; `f n + 0 = 0 + f
  (Succ n)`; `0 + f 2 = f 3 + 0`) are refused on both with identical
  messages, including the read-back `Big (f n + 0)`.
- Acceptance grew in one resource case: `chain 210000 x + 0 = chain
  210000 x` is `E-RESOURCE` on main and checks on the lane.

## 3. Shortcuts off: off, and agrees

`zero_summand` returns `None` when `shortcuts_disabled()`
(`nat_add.rs:408`), for both callers. The reference evaluator
(`reference.rs`) has its own conversion and doesn't call it. In shipped
builds the switch is constant false (`value.rs:9484-9490`). The
core.md sentence says so.

## 4. docs/core.md

The sentence in "Glued calls" is accurate: which call (the bound
`Nat.add`), which zero ("the number `0` ... as it stands"), where
(conversion and unification), why it is not a new rule (R1, R3 or
computing), and that it is off with the shortcuts. Enough for the spec.
Optional wording: it could say the same-call comparison by arguments comes
first; the code comment does (`value.rs:7174`).

## 5. The edited test

Legitimate. `a_chain_of_sums_past_the_pending_read_cap_is_refused` is a
resource test, not an acceptance theorem, and its old statement no longer
reads the chain. The new one still tests the cap, not some other limit:
with the CLI, `chain 190000 x + 1 = Succ (chain 190000 x)` checks and
`chain 210000 x + 1 = …` is `E-RESOURCE` ("recursed more deeply than
allowed", while unfolding `chain`), on both binaries, either side of
`MAX_PENDING_SEGMENTS = 200_000` (`value.rs:2505`). Its doc says why `+ 1`.

## 6. The ticket's original case

Reasoned, not run (a scratch merge needs a rebuild of `core` and
everything above it). With SW-7440 the arm's context is read back as
written, so at `m := 0` `b`'s type evaluates to the glued call `0 + (tower
7 3 % 7)` (a native with a call in an argument, `lazy_native`); against
`Big (tower 7 3 % 7)` the new rule gives the two `%` calls, equal by their
arguments (`tower 7 3` twice, `7` twice), nothing forced. So the two
together should make it fast; the verifier's `dead_branch_big_number::`
tests on the merged tree cover both halves separately, and follow-up 2
would cover them together.

## Tests run (worktree, release, 2 threads, nice 19)

| Test | Result |
|---|---|
| `stitchwort-cli` `running` `examples::soundness_examples_fail_for_the_expected_reason` | pass, 2.6 s |
| `stitchwort-driver` `proofs` `nat_add_rule::` (18) | 18 pass, 8.8 s |
| `stitchwort-driver` `proofs` `conv_shortcut::every_rejected_example_gets_the_same_verdict_without_the_shortcut`, `EXAMPLES=plus,sum,zero,add,succ,glue,lazy` (the shortcuts-off differential, named examples only) | pass, 19.5 s |
| `stitchwort-elab` `unify_conv_tests::unify_agrees_with_conv_on_closed_values` | pass, 0.6 s |
| `stitchwort-cli` `tools` `dead_branch_big_number::` (4, with the lane's new one) | 4 pass |
| Repro `docs/reviews/repros/SW-7448.sw`, `--no-cache` | lane 0.64 s; main killed at 120 s |

## Follow-ups (small, none blocks the merge)

1. **A rejected example for the rule.** No example in `examples/reject` or
   `examples/soundness` puts a glued `0 + f n` or `f n + 0` against
   something unequal, so the shortcuts-off differential doesn't exercise
   the new rule. Add one from `rej4.sw` above (`f n + 0 = 0 + f (Succ n)`,
   `0 + f n = f m + 0`, `0 + sec n = Succ n` with `sec` opaque).
2. **The family form as a test**, once merged with SW-7440: `b: Big (m +
   tower 7 3 % 7)` used at `m := 0` in a family case arm, in
   `dead_branch_big_number.rs`.
3. **Limits, for the ticket's record, not a defect:** a zero that isn't a
   literal (`z + x` with `def z := 0`) and `0 * x`, `x - 0`, `x * 1` still
   force. The general answer is the kept-calls design
   (docs/proposals/kernel-kept-calls.md), not more special cases.

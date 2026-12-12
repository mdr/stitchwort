# SW-6686 review: `if` lines (Opus, 12 Dec 2026)

Code review of lane/SW-6686 (a0d5b7784), the `if` line of
docs/proposals/early-exit.md §5 (D4061-D4066). Read: the whole diff, with
`crates/elab/src/if_line.rs`, the parser and lowering, `equations.rs`,
`effects.rs` and `check.rs` closely. Three probe runs with the lane's
release binary (two `check`s, one `test`) in a scratch project; the probe
sources are quoted below.

**Verdict.** The structure is right: a node of its own, each reading
elaborated as the nested form it names (the hash pairs in
`if-line-same-term` confirm the term claim), the trial undone through the
standard `undo::Snapshot` with navigation off, and the parser rule local
and narrow. No accepts-less (D3688) case found: every program that parsed
before parses and reads the same. The kernel checks every term, so none of
the findings below is a soundness hole; H1 and M1-M2 are meaning bugs
(the wrong reading). H1 and M2 should be fixed before merge; M1 should be
too, since its note states something false.

## High

### H1. A branch that can return is read as a check when an instance picks its type

`crates/elab/src/if_line.rs:166-170` (`reading`). The trial shows that the
branch can't return *at `Empty`*. But a check then elaborates the branch
again at the block's type `T` (`absurd: false` whenever it also fits `T`),
and at `T` it is a different program when the branch's result type is a
fresh unknown that instance search resolves. Measured:

```
interface Pick (t: Type) = { pick: Text → {Fail} t }
instance pickEmpty: Pick Empty := { pick = (s => Fail.fail s) }
instance pickNat: Pick Nat := { pick = (s => s.length) }
def choose [t: Type] [auto p: Pick t] (s: Text): {Fail} t := p.pick s

def probe1 (b: Bool): {Fail} Nat :=
  if b then choose "abc"
  7

test "p1" := Fail.toOption (() => probe1 True) == Some 3   -- passes
```

The line is a value exit (it returns 3 from the block), which D4063 says
keeps its `else` and the guide says is an error ("A branch that gives a
value can return, so `if xs.isEmpty then 0` with more lines below is an
error"). §5.2's argument ("a computation of type `{…} Empty` that
returned would return a value of `Empty`") holds for the trial's
elaboration, not for the one that is kept. Any type-directed choice does
this: an instance, and in principle a default or a coercion keyed on the
result type. It needs an instance at `Empty`, so it is rare, but it is
silent and contradicts the documented rule.

**Fix.** Decide `absurd` by parametricity instead of by `T`: after the
`Empty` trial succeeds, try the branch against an opaque type that has no
instances, no constructors and no values (a postulated `%Opaque: Type`
made once, or a rigid local type variable). If the branch fits it, its
type is free in the result, so it can't return at any type, and checking
at `T` (the nested form's term) is safe. If not (as for `choose` above, or
`Fail.stop`, whose type is only `Empty`), elaborate `Empty.absurd e` with
`e` at `Empty`: still a check, with `T` never steering the branch. Add
`probe1` as a test (accept example asserting `None`, or a reject if the
team prefers to refuse it).

## Medium

### M1. A condition that solves an earlier unknown turns a check into a step

`if_line.rs:232-257` (`fits`). The trial elaborates the whole `if c then
e else _`, so an earlier unknown solved by the **condition** counts as the
trial "deciding" it, and the line becomes a step although `e` can't
return. The lane names this as limit 2, but its effect is a missing fact
and a false message. Measured, each `E-UNKNOWN-NAME`:

```
def probe2b (n: Nat): {Fail} Nat :=
  let f := x =>
    if h: x = 0 then Fail.fail "zero"
    let ok: ¬(x = 0) := h
    x
  f n
```

```
def probe2 (xs: List Nat) (i: Nat): {Fail} Nat :=
  let slack := []
  if h: i >= xs.length + slack.length then Fail.fail "off"
  let ok: ¬(i >= xs.length + slack.length) := h
  i
```

The same `probe2b` written nested (`… then Fail.fail "zero" else` with the
lines under it) checks. The note on the error says "an `if` without
`else` whose branch can return…" about `Fail.fail "zero"`, which can't.
The condition is elaborated the same way in both readings, so what it
solves isn't the trial's decision.

**Fix.** Exempt what the condition solves: first elaborate the condition
alone in a snapshot (as the `if` would: `Bool` first, then proposition),
record the earlier metas it solves, undo; in `fits`, allow those. Simpler
alternative: run the trial with the condition elaborated for real first
and only the branch in the snapshot, if `check_if_with` can be split that
way. Add `probe2b` as an accept example.

### M2. A `?` branch in a proof is a step, not the split (D4062)

`if_line.rs:155-162`. `reading` returns `Step` for a bare `?` branch
before it asks `proof_expected`, so in a theorem

```
theorem t ∀ (n: Nat): n = 0 ∨ n > 0 :=
  if h: n = 0 then ?
  Inr arithmetic
```

is `(if h: n = 0 then ? else ()); Inr arithmetic`: the goal display shows
`()` for the `?` instead of `n = 0 ∨ n > 0`, and `Inr arithmetic` loses
`h: ¬(n = 0)` and fails. D4062 says that in a proof the line is always
the split, and `?` is how proofs are written step by step. (From the
source; not run.) **Fix:** test `proof_expected` first, then the `Goal`
rule. Add the theorem above as a test that its goal display names the
proposition.

### M3. §5.6's "fact missing below a step" note never reaches `auto`'s errors

`if_line.rs:96-125` (`below_step`) adds the note only to errors returned
through the line's own elaboration. `auto`'s obligations are reported
later, so the common case gets no note. Measured:

```
def autoNote (xs: List Nat) (i: Nat): {Fail} Nat :=
  if i >= xs.length then Fail.ensure False "off"
  xs.getLt i
```

gives `E-AUTO-STUCK` "can't decide `i < xs.length` here" with only "establish
it first, with `if h: … then … else …`", no label on the step and no note.
This is the case the proposal names as the one users meet ("when they
write `if rounds == 0 then Fail.ensure False …`, or change a failing
branch into a logging one"); only `E-DECREASING` (through
`note_below_step` in `decreasing.rs:2961`) and `E-UNKNOWN-NAME` get it.
The `E-AUTO*` arms of `missing_fact` are dead in practice. **Fix:** call
`note_below_step` where `auto`'s deferred errors are built (as
`explain_obligation` does), keyed on the error's span; add `autoNote` as a
reject example. Not a merge blocker on its own.

## Low

### L1. With an unknown expected type, a branch of type `Empty` only is an error

`if_line.rs:168` (limit 5). `absurd = !fits(expected, false)`: an
unsolved `expected` fits by being solved to `Empty`, so the wrap is never
applied, and the rest then fails against `Empty`. Measured:

```
def probe4 (b: Bool): {Fail} Nat :=
  let v :=
    if b then Fail.stop "x"
    3
  v
```

is `E-TYPE-MISMATCH` at `3`: "expected `Std.Empty`, but this has type
`Nat`", which points nowhere useful. The nested form fails the same way
(the proposal measured it), so this is not a regression, but the line
form could do better: with H1's fix it goes away (the wrap is decided
without `T`); otherwise `fits(expected, true)`.

### L2. The binder note suggests the wrong cure

`if_line.rs:110-117`. In `examples/reject/if-line-binder-below-step.sw`
the user wants `h: n = 0` below the line. The note says `h` "would be
below too if the branch couldn't return", but below a check `h` is
`¬(n = 0)`, so making the branch fail would turn this error into a type
mismatch. Suggest: "below a check (a branch that can't return) `h` would
name `¬(n = 0)`, the condition being false; `h: n = 0` is only in the
branch". The parenthesis "(as `Fail.fail` or `Abort.abort` can't)"
also reads oddly after "couldn't return"; "(as `Fail.fail` can't)" once
is enough.

### L3. Repeated `h` binders: the note and label can come twice

`below_step` runs at every step above the error, and the binder test is
by name only (`e.message.contains("`h`")`). Two step lines that both bind
`h` (common: `if h: …` is a habit) put two "this `if` does its branch and
carries on" labels and two identical notes on one `E-UNKNOWN-NAME`. Only
the innermost step that binds the name should add it. (From the source.)

### L4. `step_lines` isn't undone with a trial or a retried attempt

`if_line.rs:80-83` pushes to `Decl::step_lines`, which `Snapshot` doesn't
cover. A line read as a step in an undone trial (an inner `if` line in an
outer line's branch) or in an attempt that is later retried with more
unknowns solved (when the reading can change, M1) leaves an entry, and
`note_below_step` may then label an `E-DECREASING` with a step that is a
check in the kept elaboration. Cosmetic; fix by truncating to the
snapshot's length on restore, or recording the reading only on the kept
path.

### L5. Equations of a pure step (limit 3)

`equations.rs:327-333`, `3939-4055`. Only a pure definition reaches this
with a step, and a pure step's branch is a `()` that performs nothing, so
the line is always `W-NO-EFFECT` already. The misnaming (the rest's own
split listed under the step's `ifTrue`/`ifFalse`) is user-visible only
in `f.eq.*` names of a definition that already warns. Acceptable; cleaner
would be to treat a pure step's line as transparent in `tail_split`
(descend into `rest` with no split), which is what its term is.

### L6. `L-IF-NAME-UNUSED` on an `if` line spans the whole rest, and has no fix

`lint.rs:2495-2513` uses the `IfLine`'s `span`, which runs to the end of
the block, so the hint underlines every line below. `fixes.rs:581` matches
only `Expr::If`, and re-parsing the span's text as one expression won't
give an `if` line, so the quick fix silently isn't offered. Use `line` for
the label; extend `if_name_unused` (or document the gap).

### L7. The new `E-PARSE` note is shown where an `else` was written

`parser.rs:3517-3531` adds the note to every "expected `else`". In
`examples/reject/else-left-of-its-if.sw` the user wrote the `else`, too
far left; the note about leaving `else` out doesn't apply. Skip the note
when the error is the "is at or left of the enclosing block's column"
form.

## The walkers (check 4)

Every `Expr::If` site in `crates/` was checked (`grep -rn 'Expr::If\b'`).
The ones without an `IfLine` arm, and why that's fine:

- Construction only: `derive_ord.rs:730`, `derive_decide.rs:375`,
  `lower/exprs.rs:264`, `lower/comprehension.rs:233`, `lower/binding.rs:825`.
- Pattern lints and hints that recognise a nested `if` shape
  (`lint.rs:2705, 2799, 3460, 3903`, `lint_guard_repeat.rs:107, 307`,
  `lint_comprehension.rs:234, 282, 354`, `hint_quote.rs:153`): they don't
  fire on `if` lines, consistent with D4066 (no hint).
- `check.rs:3854` (`infer_if`) and `effects.rs:3345` see only the nested
  form. `effects.rs:3231` notes hover for the nested `If`, at the line's
  span. `no_effect.rs:154` (`without_statements`) treats an `IfLine` as a
  statement, the conservative answer.
- `check.rs:13445` (`results`, for `whole_test`): `whole_test` returns
  early for an `IfLine`, so a `Prop`-valued block with an `if` line is
  checked by pushing in. Harmless.
- `fixes.rs:581`: L6.
- `crates/rt`: its own IR's `If`, not the AST.

The `IfLine` arms added in `autobind.rs`, `nav.rs`, `module.rs`
(`names_and_proofs`, which also adds a `Std.Empty` reference so the
trial's name resolves), `dot.rs`, `numbers.rs`, `proof_chain.rs`,
`arrow_bind.rs`, `lint_arbitrary_fuel.rs`, `ast.rs` (`has_nested`,
`take_children`) and `tree/spans.rs` are right. Two scope the binder over
`rest` for both readings (`nav.rs`, `dot.rs`); below a step that use is an
error anyway, so at worst go-to-definition on the bad `h` jumps to the
binder, which is helpful.

Address-keyed state: the nested form is a clone, so anything keyed by
`Expr` address from the source tree misses it. `performs_memo` is safe
(its scopes outlive the clone, by its own design); `whole_test`'s
`not_coerced` doesn't reach an `IfLine` (above). Nothing else found.

## Proofs (check 3)

"Proof" is `check::proof_expected(expected)`, the test `check_if_with`
already uses: `true` for a known proposition, `false` for data and for an
unsolved type. Apart from M2 it can't misfire into a step in a theorem
with a stated type. With an unknown expected type (an unannotated `let`
in a proof) a proof branch is neither `Empty` nor `()` and gets the
value-exit error, loud and only slightly misleading. An effectful
definition can't return a proof (it needs a `ProofBox`), so a "step in a
proof" never has a use that D4062 takes away.

## Messages (check 6)

- Value exit (`if-line-value-exit` snapshot): accurate and helpful; the
  `let _ := …` variant for a performing branch is a good touch. H1 makes
  "unless it can't return" not quite the rule today.
- Step/`h` note: L2, L3. Step/`E-DECREASING` note
  (`if-line-step-decreasing`): good. Fact note for `auto`: M3. The
  "whose branch can return" phrasing is false under M1.
- `E-PARSE` note: accurate; L7.
- `W-NO-EFFECT` on `if done then ()`: right, and the note ("doesn't end
  the block … remove the line") says the one thing a reader might have
  got wrong.
- Hover naming the reading (§5.6): not done (limit 1). With M1 and H1 the
  reading is the thing a user most needs to see; worth a ticket.

## Formatters (check 7)

- `crates/fmt/src/printer/rules.rs:2311-2325`: one line when it fits,
  else the branch at 2, never an `else` added or taken away (the node
  holds only through the branch, so the next line can't be joined). The
  unit test covers both layouts. Untested: a comment after `then`
  (`if c then -- why` with the branch below): `if_` uses `branch_sep`
  and checks `ends_line_with_comment_before`; `if_line` uses a plain
  `Doc::Line`. If the general trailing-comment machinery forces the
  break this is fine, but it wants a test, since joining would comment
  out the branch.
- `tools/fmt` refuses (D4065): `Slice6a.sw` has two `fails` tests, a step
  and a check. Its parser expects `else`, so no `tools/fmt` change was
  needed, as §8 said. The two formatters agree in the required sense
  (one formats, the other refuses).

## Tests missing (check 8)

Each of these would have caught a finding:

1. H1: `probe1` (an instance at `Empty`).
2. M1: `probe2b` (condition types an earlier unknown).
3. M2: a theorem with `if h: … then ?` and a goal-display assertion.
4. M3: `autoNote` as a reject example with the step note.
5. L1: `probe4`.
6. The formatter with a comment after `then`.

And for coverage: an `if` line in a `match` arm, a lambda body and a
`handle` clause; an `if` line inside a check's branch block (nested
trials); a step in a pure definition with equations; an `if` line in a
`let p <-` block (the proposal's `None` value exit).

## Cost (check 9)

- Clones: `nested` clones `rest` once per line, so a block of `n` `if`
  lines among `m` lines clones about `n·m/2` lines' trees: 10 lines, all
  `if` lines, is about 50 line-clones, microseconds next to elaborating
  them. Quadratic, but only in pathological generated code. `Expr`'s
  `Clone` is derived and recursive along `rest`, as deep as the block is
  long; the elaborator already recurses that deep on the same chain, so
  no new stack limit.
- Trials: the condition and branch are elaborated up to three more times
  (`Empty`, `T` or `()`, and `value_exit` on error). An `if` line inside
  another line's branch is re-tried in each outer trial, so the cost is
  about 3^d in the nesting depth `d` of `if` lines inside branches; `d`
  is 0 or 1 in practice. Not a concern for ~10-line blocks.

## Nits

- `parser.rs:3517-3531`: the `map_err` closure's `match` is not
  rustfmt-shaped (rustfmt gave up on the long string); reformat by hand.
- `if_line.rs:241`: the `fits` doc could say that the condition is part
  of the trial (it is why M1 happens).
- `module.rs:4824-4833`: the new `EMPTY_TYPE` static is inserted between
  `DECREASING_PROOF`'s doc comment and the static it documents, so the
  doc "A reference no declaration can have: a `[decreasing := …]`
  argument…" now sits on `EMPTY_TYPE`.

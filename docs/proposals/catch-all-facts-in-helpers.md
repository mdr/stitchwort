# Catch-all facts in lifted helpers

**Status:** design note for a bug fix, 19 December 2026 (SW-7343; Fable,
paper lane; no code changed). It follows the diagnosis,
[docs/reviews/SW-7343-auto-nested-match.md](../reviews/SW-7343-auto-nested-match.md),
and settles what that left open. Nothing here is Matt's: no syntax, no
kernel rule, no narrowing; programs that fail today check, and (section 2)
no program that checks today changes its terms or hashes.

Claims are marked **[source]** (read in the worktree at `04bc198c69`),
**[probed]** (main's release binary, `check --no-cache`; probe `j` in the
lane's scratchpad `SW-7343d`, and the diagnosis's `a` to `i`) or
**[reasoned]** (argued from the source, not run).

## In plain words

**The problem.** In a catch-all arm after number, character or text
patterns, the checker knows the variable isn't one of the literals only as
a mark on the variable. A `match` or local definition inside the arm that
becomes a helper function takes the variable as a plain parameter, the mark
is lost, and the kernel refuses a helper whose body needed it.

**The change.** When the kernel refuses such a helper, lift it again with
the facts as proof parameters (`n ≠ 3`) and a number test at the top of
its body whose impossible arms those proofs close, so the body is again
where the mark holds. Calls pass the proofs, made from the mark where the
call stands.

**What it should do.** The eleven failing probes of section 6 check.
Helpers that check today are built exactly as today (same terms, same
hashes, same run-time code); a helper that gets the facts pays one number
comparison per literal per call at run time [estimated].

## 1. What is confirmed

- **Marks are number sets on variables, nothing else [source].**
  `Head::Var(usize, Apart, ProofMark)` and `apart_of` (`crates/core/src/
  value.rs`) give a set of numbers only for a variable on its own; the one
  place the elaborator makes a mark is the default of `Tree::NumCase`
  (`crates/elab/src/lib.rs`, near line 9301), which adds the arms' numbers
  to those already known. A character or text catch-all marks the code
  variables its case split introduced.
- **So the wrapper is always a number case [probed].** With a character
  outside, the refused helper's argument is `MkChar code✝ valid✝`; with a
  text, `MkText ['a', MkChar code✝ valid✝, ..tail✝]`; with `| 3 | Zero |
  Succ k`, it is `Succ k`. In each the helper captures the split's
  variables (`code✝`, `k`), and the mark is on those. The rule below is
  therefore about each captured variable's own set, not about the fact the
  user wrote (`d ≠ 'k'`).
- **More shapes fail than the diagnosis listed [probed]**, all with the
  same message: a local definition in the arm (`def go (k: Nat): n ≠ 3 :=
  auto`), a helper inside a helper, a helper that calls its owner
  recursively (so is checked in the owner's group, not on its own), and
  the character and text forms.

## 2. Decision 1: on refusal, not always

**On refusal.** The plain helper is tried first, exactly as today; the
facts are added only to helpers the kernel refused.

Why not always (every helper that captures a marked variable):

- **It would break proofs that check today [reasoned].** A call of a
  helper with facts carries proof arguments that are well-typed only where
  the variable is marked. Any step that re-checks the call with the
  variable generalised stops working: `rewrite` with an equation about `n`
  (its motive abstracts `n`, and the transport no longer checks), a lifted
  proof whose statement mentions the call (the theorem's `n` is plain;
  `inline_proof` looks for this only in the proof, not the statement), and
  the readers of helper bodies (equations, arm display, `MatchColumns`)
  would meet a number case above the tree they expect. Today such a call
  is `%match1 c n`, which generalises freely. Always would trade a fix for
  regressions in working code.
- **Run-time cost** on every call of helpers that never needed the fact.
- Hashes would change for existing helpers. That is migration and doesn't
  count (D2303); the first point is the reason.

The end state of on refusal is also the better one: a helper depends on
the facts exactly when its body does.

**Determinism.** The kernel's verdict on a term is a function of the
term, so "refused plain" is a property of the source. The mechanism
(section 3) uses the declaration's existing attempt loop, whose path is
deterministic, and is arranged so that a program that checks today never
enters the new step: its helpers, terms and hashes are today's by
construction, not by measurement.

**Considered and dropped:** deciding by whether elaboration *used* a mark
(a flag set by `Apart::excludes`). Evaluation is lazy, glued and cached,
so what gets evaluated depends on order; the flag would not be a function
of the source.

## 3. The mechanism

### 3.1 Which helpers, and when

Three pieces of per-declaration state, cleared with the declaration:

- `fact_candidates`: for the current attempt, each helper declared whose
  draft captures a level `l` with `apart_of(&draft.env[l])` not empty and
  which is not yet wanted: `(DefId, span)`. Filled in `resolve_batch` (it
  runs for the lift and for `preadmit`), cleared at the start of each
  attempt.
- `fact_refusals`: spans from `fact_candidates` whose group the kernel
  refused in this attempt, non-fatally (`undo::fatal` errors never
  count). Recorded at the calls of `kernel::define_group` that can hold a
  helper: in `resolve_batch`, and the owner's joined group (`lib.rs` near
  3991, `partial.rs` near 556, `decreasing.rs` near 1413). All of the
  refused group's candidates are recorded, since the kernel names only
  the first failure.
- `facts_wanted`: spans whose helpers are lifted with facts. Only grows.

In the attempt loop (`lib.rs`, the loop that calls `build::again` then
`preadmit`), at each of the two places that today `return Err` after
`preadmit` found nothing more to admit (not the return for a body with a
syntax error): if `fact_refusals` holds a
span not in `facts_wanted`, add them and `continue`. Everything before
that point is untouched, so today's remedies (builds, early admission,
declining) run first and exactly as now. The loop ends: `facts_wanted`
only grows and is bounded by the declaration's helpers.

`resolve_batch` may close the addition over callers: a candidate that
calls a wanted helper must pass it transports, which need the mark, so it
would be refused next time round anyway. Adding it at once saves an
attempt per nesting level and gives the same result [reasoned]; the
build lane's choice.

If the attempt with facts fails too, its error is the one reported (it
was checked with the marks in place, so it is about the program).
A genuinely wrong helper under a catch-all costs one extra attempt.

### 3.2 What a helper with facts is

In `Elaborator::parts`, for a draft whose span is wanted. Let the marked
captures be `x_1 … x_r` in capture order, `x_j` with numbers `k_j1 <
… < k_jm` (`Apart::numbers`, sorted).

1. **Parameters, after all the captures**, in that order: `(%ne: x_j =
   k_ji → Void)`, explicit. Trailing, so every position computed from the
   captures (`MatchColumns`, `capture_seeds`, `in_helper`, print labels'
   `levels`) is unchanged. For a local definition they come after its
   captures and before its own parameters.
2. **Body.** At the root of the helper's case tree (for a local
   definition, under its own lambdas), one `NumCase` per marked capture,
   nested in capture order: `NumCase(x_j, [k_ji => absurd (%ne_ji Refl)],
   default => rest)`, `absurd` being `Void.impossible` or `Void.absurd`
   by the goal's sort, as `cases::absurd` chooses. In the defaults the
   kernel's `check_num_case` marks `x_j` with the same set the body was
   elaborated under.
3. **Call.** For each fact, the transport `literal_facts::prove` makes:
   `h => J (y q => M y) Trivial h`, with `M` a closed definition `y =>
   NumCase(y, [k => Void], Unit)` of type `Nat → Prop`. The transport
   mentions only `x_j` and `M`, so the same argument serves every call:
   from the owner's arm, from an enclosing helper's default (which is why
   an enclosing helper that calls it needs facts too), and a local
   definition's call of itself.

`parts` takes `&self` and cannot declare `M`. It returns the facts it
needs (`(level, number)` in parameter order); `resolve_batch` declares
the motives and appends the arguments. Motives are keyed under the helper,
`{key}.%apart1…`, so no `%match` number moves. They appear only in
arguments, never in the helper's type or body.

All marked captures get facts, not a chosen subset: the rule restores the
elaboration context and needs no analysis of which fact the body used.

**Not covered:** a helper whose *type* (its goal, or a later capture's
type) is well-formed only under the marks. `declare_helper` refuses it
before any body is seen, as today (`E-MATCH-MOTIVE`). No probe produced
one; if the build lane meets one it files it, it doesn't stretch the
design.

### 3.3 Decision 2: one record, used by every path that builds a call

`Resolved` gains `facts: Vec<Fact>`, `Fact { level, number, motive }`, in
parameter order; empty for every helper made today. One function builds
a call's arguments from a `Resolved` (captures, then facts) and is the
only way to do it. The paths:

| Path | Today | With facts |
|---|---|---|
| `resolve_batch`, both `Resolved { … }` sites | captures from `ordered[i]` | also `facts`, from what `parts` returned |
| `admitted_match` (`lift.rs`) | applies `resolved.captures`, compares the type with the goal | after the captures, for each fact: `cx.env[level]` must be the variable with `number` in its `apart_of` set, else `None` (drafted afresh, as for any context that doesn't fit); the argument is the transport from the recorded `motive`; the type is stepped through the fact's `Pi` before `conv_now` |
| `preadmit` candidacy (`local.rs`) | by finished terms and what they call | unchanged: a helper refused in `preadmit` is left out as now, and recorded in `fact_refusals` |
| `Preadmitted::locals` and the call sites reading `.captures` (`local.rs:330`, `decide_match.rs:152` and `:283`) | apply captures | through the one function; a use where the marks are missing is an error that names the fact, not a silent plain call |
| `reuse_helper` | same type and body as a final helper | unchanged code: type and body don't mention motives, so two wanted `match`es alike in every arm compare equal; the reusing call gets its own motives and arguments |
| the read-back memo (`unrefine_before`, keyed `(meta, goal?, depth, lets, before)`) | caches the draft's own terms | untouched: the wrapper and parameters are added in `parts` after reading back, never stored under those keys |
| `lifted_type` | `parts` without a body | same `parts`, so the same parameters |
| `run_body` (a `let` as a parameter) and `run_twin` | optional run-time forms, each allowed to be absent | **none for a helper with facts** in this lane: both are checked against, or apply, the helper where no mark holds. The helper runs its own body. A follow-up may thread the facts through |
| `defaults.rs` `.captures` | a different record (defaults) | not affected |

Reuse can't mismatch because wantedness is keyed by span within the
declaration and survives attempts; a helper admitted plain was accepted
by the kernel and stays plain; and a plain helper can never have been
admitted early while calling one that was refused.

## 4. Decision 3: nesting, characters, texts

- **Nested helpers** compose with no extra rule: the inner helper's call
  stands in the outer's default arm, where the kernel has the mark again,
  and its arguments are closed transports (3.2 step 3).
- **An inner catch-all inside an outer one** (`natInner`): the inner
  `match`'s own tree marks its own variable; the helper gets facts only
  for the captured outer one.
- **Characters and texts** need nothing special (section 1). A text
  catch-all is several leaves with different marks; each leaf's helper is
  a different call context, and `admitted_match` checks the marks at the
  call.

## 5. Cost and hashes

- **Checks today:** no change to terms, hashes, kernel work or run-time
  code [reasoned: the new step is reached only where an error is returned
  today].
- **Fails today, fixed:** one more attempt at the body per round of
  refusals (one round with the closure of 3.1); per helper, `m`
  parameters and one `NumCase` of `m` arms; per fact, one four-line
  motive definition per helper.
- **Per call at run time:** up to `m` number comparisons. Proof
  parameters aren't computed (`docs/syntax.md`, blocks: "a proof or a
  type isn't computed at all"); the build lane confirms the extracted
  code of one test drops them.

## 6. Tests for the build lane

Example files under `examples/accept/` (each fails before the fix: show
it), by `task test:one` on the examples test that runs them:

1. `catch-all-facts-in-helpers.sw`: `oneArm` (the diagnosis's reduction),
   `nonTail`, `handTrick`, `letOutside`, `nested` (`byComputing`, no
   `≠`), `natInner`.
2. In the same file, from probe `j`: `localDef`, `charOuter`,
   `textOuter`, `helperInHelper`, `recursive` (helper in the owner's
   group).
3. A theorem that restates a wanted `match` and is proved about its
   owner with the inner scrutinee a variable, so `reuse_helper` must find
   it.
4. A body that is re-attempted with a `match` admitted early: a wanted
   `match` beside an error-then-build site, so `admitted_match` builds the
   call with facts on the second attempt.
5. A run: `test` lines calling `nonTail` and `recursive` at the literal
   and off it, compared with the values expected.
6. `examples/goals/`: a hole inside a wanted helper's arm; the goal shows
   the `match`, not `%ne` parameters or `%apart` names.
7. `examples/reject/`: a wrong proof inside such a helper (`n ≠ 4` by
   `auto` after `| 3`) still fails, with the message of the second
   attempt.

Hash snapshots (`hash_stability` prelude, examples, projects): **no
existing entry may change**; the only differences are the new example
files' entries. A changed existing hash is a bug in the lane, not a
snapshot to re-record. Run the three `hash_stability` tests by name, and
the existing `catch-all-facts` accept and goals examples and
`text-pattern-catch-all`.

Docs in the same lane: a paragraph in `docs/proposals/catch-all-facts.md`
and the guide's catch-all section that the facts hold inside nested
`match`es and local definitions too (SW-7346 has the interim wording).

## 7. Plan

- **Build:** Opus (term generation in `lift.rs`, a core path), expected
  60 min of agent time, stop and report at 90. Order: `Fact` and the one
  call builder (no behaviour change, hashes checked); `parts` and motives
  behind `facts_wanted`; the three state sets and the loop step;
  `admitted_match`; tests.
- **Review:** Opus, of the diff, with this note; it changes generated
  kernel terms (D2364). Points to check: the plain path is byte-for-byte
  today's; every reader of `Resolved.captures` goes through the builder;
  `fact_refusals` ignores fatal errors; no hash moved.
- **Fallbacks, the lane's to take and report:** if the kernel won't have
  the root `NumCase` above a local definition's tree, put it under the
  lambdas as 3.2 says or leave local definitions to a follow-up ticket
  with the probe; if threading facts through an early-admitted local
  definition's by-name calls grows past the estimate, keep wanted local
  definitions out of early admission instead.

## 8. Findings

- The message for a refused helper blames the innermost term and adds
  two notes about `match` identity that aren't the cause (SW-7346 has
  it); moot for this cause once fixed.
- `inline_proof` checks `uses_marks` on the proof only. A lifted proof
  whose *statement* needs the marks is a separate, existing gap; worth a
  probe and a ticket.
- Follow-up: run bodies and twins for helpers with facts (3.3), if a
  profile ever shows one hot.

## 9. As built (SW-7343, with SW-7352)

Built 20 December 2026 (Opus build lane). Where it differs from the
sections above:

- **One fact per marked capture, not per number.** The parameter is
  `(%apart: M x)`, with `M` the closed motive `y => NumCase(y, [k₁ … kₘ
  => Void], Unit)` (`{key}.%apart1`, …, one per marked capture), and the
  call passes `Trivial`, which checks exactly where `x` is marked apart
  from every `kᵢ`. In the wrapper's arm for `kᵢ` the parameter's type
  computes to `Void`, and the arm is an empty `case` on it (core.md, Case
  trees, rule 5), so no `J` transport and no choice between
  `Void.impossible` and `Void.absurd` is needed. Same kernel argument as
  3.2, fewer terms.
- **State.** `lift::MarkRetries` in `Preadmitted` (cleared with the
  declaration): `facts_wanted`, `proofs_in_place`, and `refused`, filled
  where the kernel refuses a component in `resolve_batch` (any member with
  a marked capture) or a lifted proof's statement in `declare_helper`.
  The step in `local_retries` runs after `preadmit` and `declining`, as 3.1
  says. No closure over callers: an enclosing helper is refused on the next
  attempt and wanted then.
- **Early admission.** A wanted helper is never a `preadmit` candidate nor
  reused (`reuse_helper`): it is drafted afresh on each attempt, so no path
  that builds a call from `Resolved.captures` meets one, and `Resolved` is
  unchanged.
- **Names.** Before this, a kernel refusal at lifting always ended the
  declaration, so no attempt after one had declared helpers. The kernel
  keeps what the given-up attempt declared (refused or not), so the
  retry numbers its `%match`es and `%proof`s past those names
  (`MarkRetries::taken`, read by `keys`), and no `%` name is declared
  twice (`hash_stability`'s `no_helper_twice`). The given-up helpers stay
  in the environment, unreferenced. A local definition's own name can't
  move (`f.go` is how source names it): the kernel has the refused `f.go`
  and the new one, and the scope binds the new one, since a refused local
  definition is dropped from `local_helpers`, and so is an earlier
  attempt's admitted one when the definition is lifted with facts again
  (it is never admitted early, so each attempt lifts it afresh; review
  repro `localGo`). The `%apart` motives are numbered past `taken` too,
  since a local definition's key repeats across attempts. Rewinding the kernel to the
  attempt's start instead would leave rows in tables that can't forget
  (`Tables::lifted`) naming reused ids.
- **Lifted proofs (SW-7352)** are never given facts: one refused while a
  capture is marked is kept in place (`inline_proof`), which covers the
  statements that are well-formed only under the marks (its §1, `PA`,
  `PF`). "Not covered" in 3.2 narrows to a `match` or local definition
  whose own type needs the marks.
- **Not covered: a helper joined to its owner's group** (one that calls
  its owner, probe `recursive`). The owner's group is defined after the
  attempt loop has returned, so its refusal has no attempt to retry; it
  fails as before (follow-up ticket).

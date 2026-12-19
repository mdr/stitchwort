# SW-7352: lifted proofs that need a catch-all's marks

**Status:** diagnosis, 19 December 2026 (Fable, paper lane; no code
changed). It follows
[SW-7343-auto-nested-match.md](SW-7343-auto-nested-match.md) and
[docs/proposals/catch-all-facts-in-helpers.md](../proposals/catch-all-facts-in-helpers.md)
(the design, finding 2 of its section 8). Claims are marked **[probed]**
(main's release binary, `check --no-cache`, with
`STITCHWORT_KERNEL_DEBUG=1`; probe files `PA` to `PL` in the lane's
scratchpad `SW-7352/p`), **[source]** (read in the worktree at
`460b00d5ba`) or **[reasoned]**.

## In plain words

**The problem.** In a computing definition, a tactic's proof (`arithmetic`,
`rewrite`, an `[auto]` argument) is moved out into a small theorem of its
own, which takes the variables in scope as plain parameters. In a
catch-all arm after `| 3 => …`, the knowledge that `n` isn't `3` is a mark
on `n` and doesn't travel. The checker keeps such a proof in place only
when it recognises one particular shape in the proof (the `n ≠ 3`
transport). Any other reliance on the mark, in the proof or in the
statement, is missed and the kernel refuses the theorem. It is a real gap,
and wider than the ticket's title: six probes fail.

**The change.** When the kernel refuses a lifted proof's theorem (its
statement or its proof) and a variable in its scope carries a mark, leave
the proof where it was written, as is already done for the recognised
shape.

**What it should do.** The six failing probes check; nothing that checks
today changes its terms or hashes (the new step is reached only where an
error is returned today). Estimated, not measured.

## 1. Probes

Every probe is the catch-all arm of `match n with | 3 => 0 | _ => …` in a
`def` returning `Nat`, with

```
def g (n: Nat): Nat := match n with
  | 3 => 0
  | _ => 1
def apart (n: Nat) [auto ok: n ≠ 3]: Nat := n
def needs (n: Nat) [auto ok: g n = 1]: Nat := n
def T (n: Nat): Type := match n with
  | 3 => Bool
  | _ => Nat
```

| Probe | The arm | Result **[probed]** | What the kernel refused |
|---|---|---|---|
| `PA` `stmtCall` | `(let p: apart n + 0 = apart n := arithmetic; 1)` | fails, `E-MATCH-MOTIVE` "this `match` can't be given a type" | the theorem's **statement** (refused at declaration) |
| `PF` `typeNeeds` (owner has `(x: T n)`) | `(let p: x + 0 = x := arithmetic; x)` | fails, `E-MATCH-MOTIVE`, same words | the **statement** |
| `PB` `stmtTrue` | `(let p: g n + 0 = 1 := arithmetic; 1)` | fails, `E-TYPE-MISMATCH`: expected `g n + 0 = 1`, has `1 = 1` | the proof, `%proof1` |
| `PC` `autoArg` | `needs n` | fails, `E-TYPE-MISMATCH`: expected `Decidable (g n = 1)`, has `Decidable (1 = 1)` | the proof, `%proof1` |
| `PD` `namedArg` | `needs n [ok := byComputing]` | fails, `E-REFL`: "`g n` and `1` aren't equal" | the proof, `%proof1` |
| `PE` `capturedLet` | `(let q: g n = 1 := byComputing; let p: g n + 0 = 1 := rewrite q; 1)` | fails, `E-REFL` at the first `let` | the proof, `%proof1`, which folds `let q := byComputing` in |

Controls, all passing **[probed]**:

| Probe | The arm | Why it passes |
|---|---|---|
| `PG1` | `(let p: n ≠ 3 := auto; 1)` | not lifted, or kept in place by `uses_marks` |
| `PG2` | `apart n` | the `[auto]` proof is the transport; `uses_marks` keeps it in place |
| `PG3` | `(let q: g n = 1 := byComputing; 1)` | a plain term isn't lifted |
| `PI` | `(let p: apart n = apart n := byComputing; 1)` | the statement needs the mark, but nothing is lifted |
| `PH` | a `theorem` owner, `Inr arithmetic` for `g n + 0 = 1` | proofs are lifted only out of computing bodies (`lifts_proofs`) |
| `PL` | `x + 1` with `(x: T n)` | in place |

Two of the refused theorems, from `STITCHWORT_DUMP_KERNEL` **[probed]**:

```
PB.stmtTrue.%proof1
  type:  ∀ (n: Nat) => PB.g n + 0 = 1
  value: n => Omega.proveEq (MkEnv [] []) [] (NLit 1) (NLit 1) … byComputing byComputing Trivial

PE.capturedLet.%proof1
  type:  ∀ (n: Nat) => PE.g n = 1 → PE.g n + 0 = 1
  value: n q => let q := byComputing; byComputing transported along (Eq.flipped q)
```

`PB`'s statement is false as generalised (`n = 3` gives `0 + 0 = 1`).
The tactic saw `g n` already computed to `1` and proved `1 = 1`.

So the answer to the ticket's question is **yes, and more**: there are
two gaps, neither found by `uses_marks`.

1. **The statement is ill-typed without the mark** (`PA`, `PF`). In `PA`
   the statement holds `apart n` with its `[auto]` argument, the
   transport, which checks only where `n` is marked. In `PF` it is `x + 0
   = x` with `x: T n`, a `Nat` only under the mark.
2. **The statement is well-typed but the proof holds only under the mark,
   by computation** (`PB` to `PE`). No transport appears anywhere: the
   mark was used by the evaluator while the tactic or `byComputing` ran.

## 2. Cause

**[source]** `lift_proof` (`crates/elab/src/lift.rs:443`) drafts a
theorem for a proof made by a tactic (`tactic_against`,
`check/checking.rs`), an `[auto]` argument (`auto_proof_arg`) or a named
proof argument (`check/apply.rs:743`), when the owner is a computing
definition. `resolve_batch` then either keeps the proof in place
(`inline_proof`, `lift.rs:2002`) or declares the theorem
(`declare_helper`) and defines it (`kernel::define_group`).

`Elaborator::parts` builds the theorem's type and value with a plain
`Pi` and `Lam` per captured variable, so the marks are gone, exactly as
for a lifted `match` (SW-7343). `inline_proof` keeps a proof in place for
marks only when `literal_facts::uses_marks(proof)` holds: the proof
contains a `J` from `Trivial` along a lambda motive, the transport
`literal_facts::prove` makes. That is a test of one spelling in the
proof:

- it doesn't look at the statement (`PA`: the transport is in the
  statement, and the `omega` proof doesn't mention it);
- it can't see a type that computes only under the mark (`PF`);
- it can't see a conversion the evaluator did with the mark (`PB` to
  `PE`). No test of the term's spelling can: the dependence is in what
  the kernel would compute, not in what is written.

The refusals then surface through two different paths: at
`declare_helper`, which rewords any refusal of a non-local helper's type
as `E-MATCH-MOTIVE` "this `match` can't be given a type" (there is no
`match` in `PA` or `PF`), and at `define_group`, reported at the
innermost term.

## 3. Does the SW-7343 design cover it?

Partly, and by accident **[reasoned from the design and the source]**.

- **Gap 2 (`PB` to `PE`): covered if proof drafts are candidates.** The
  design's `fact_candidates` is "each helper declared whose draft
  captures a level with a non-empty mark", filled in `resolve_batch`,
  which lifted proofs pass through; `proof_captures` captures every
  variable in scope, so `n` is captured. The theorem would be lifted
  again as `∀ n (%ne: n = 3 → Void) => g n + 0 = 1` with a number case
  at the root of its proof, and that checks. The design never says
  whether proofs are meant; its tests have none.
- **Gap 1 (`PA`, `PF`): not covered.** It is the design's own "Not
  covered" case (3.2: a helper whose type is well-formed only under the
  marks; "No probe produced one"). `PA` and `PF` are two. The refusal
  happens in `declare_helper`, which the design doesn't record in
  `fact_refusals`, and added parameters and a number case in the *value*
  don't make the *type* well-formed.
- **A related helper, covered:** `PK`, a non-tail `match c` under the
  catch-all whose arms use `x: T n` as a `Nat`, fails today in the
  helper's body, not its type (`∀ c n (x: T n) => Nat` is well-formed),
  so the design's number case fixes it **[probed that it fails in the
  body; reasoned that the design fixes it]**. A lifted `match` whose
  *goal* needs the mark is still the design's uncovered case; this lane
  didn't construct one.

## 4. Fix

One rule for lifted proofs, in place of the design's facts for them:

> A lifted proof whose theorem the kernel refuses, statement or proof,
> while a variable in its scope is marked, stays where it was written.

In place, the proof is checked with the owner, in the catch-all arm's
own case tree, where the kernel has the mark: that is why `PG2`, `PG3`
and `PI` pass today. It is the remedy `inline_proof` already applies to
the one shape it recognises, extended from "the proof is spelled with a
transport" to "the kernel says so".

Why in place rather than facts, for proofs:

- It covers both gaps with one rule. Facts can't fix gap 1 without also
  wrapping the theorem's type in a number case (a type computed by a
  large elimination), a second mechanism.
- A proof isn't run, so there is nothing a separate theorem buys at run
  time; the only loss is that the owner's hash includes this proof, as
  it does today for every proof `uses_marks` keeps in place.
- It composes with the design's helpers with no extra rule
  **[reasoned]**: a proof kept in place inside a `match` helper makes
  that helper's body need the mark, the kernel refuses the plain helper,
  and it gets facts; a proof that calls a helper with facts holds
  transports, which `uses_marks` already keeps in place; a statement
  that mentions such a call (the hazard the design's section 2 names) is
  gap 1.

Mechanism, using the design's attempt loop (3.1), so that nothing is
undone inside `resolve_batch`:

1. A per-declaration set `proofs_in_place` of spans, which only grows
   (beside `facts_wanted`). `inline_proof` returns "in place" at once for
   a draft whose span is in it.
2. Proof drafts are **not** `fact_candidates`. Instead, a proof draft
   whose spine has a variable with a non-empty `apart_of` is recorded
   when its theorem is refused non-fatally (`undo::fatal` never counts),
   at **both** sites: `declare_helper` (the statement) and the
   `define_group` of its component (the proof).
3. The loop's new step treats `proofs_in_place` like `facts_wanted`: if
   this attempt recorded a span not yet in the set, add it and
   `continue`.

If the attempt with the proof in place fails too, that error is
reported; it was checked with the marks, so it is about the program. The
set is keyed by span and is a function of the source (the kernel's
verdict on a term is), so hashes are stable. A program that checks today
never reaches the step: same terms, same hashes.

Not a narrowing: nothing is refused that is accepted today.

Considered and dropped:

- **Test the statement with `uses_marks` too.** Three lines, and it
  fixes `PA` only; `PF` and gap 2 have no spelling to find.
- **Always keep proofs in place under a marked variable.** Simple, but
  it moves proofs that lift fine today into their owners, changing
  terms the kernel accepts for no gain; on refusal gives the better end
  state (a proof is in place exactly when it must be).

A smaller thing to fix in the same lane: `declare_helper`'s rewording
says "this `match`" for a lifted proof's statement. With the fix the
case is gone for marks, but a proof draft refused for another reason
still gets a message about a `match` that isn't there; it should say
"this proof's statement" for `draft.proof`.

## 5. Tests for the fix

In `examples/accept/catch-all-facts-in-helpers.sw` (the design's file),
or a file beside it if this lands separately: `stmtCall`, `typeNeeds`,
`stmtTrue`, `autoArg`, `namedArg`, `capturedLet` from section 1, each
shown failing first. One more for composition: `stmtTrue`'s `let` inside
an arm of a non-tail `match c` under the catch-all (a proof in place
inside a helper with facts). A `reject` example: `let p: g n + 0 = 2 :=
arithmetic` under the catch-all still fails, with the second attempt's
message. Hash snapshots: no existing entry changes.

## 6. Estimate and order

- **With SW-7343's build lane (recommended):** the loop step and the
  refusal records are that lane's; this adds one set, one more recording
  site, two lines in `inline_proof`, the message and seven tests. Opus
  (term generation in `lift.rs`, a core path), about 15 to 20 minutes of
  agent time on top of the design's 60, and the same Opus review. The
  design note gets a paragraph: proof drafts are kept in place, not
  given facts, and "Not covered" narrows to a lifted `match` or local
  definition whose type needs the marks.
- **On its own, before SW-7343:** the loop step has to be built here
  first. Opus, about 35 to 45 minutes, then review. No reason to prefer
  it: the two would then meet in the same loop.

## 7. Other findings

- **`STITCHWORT_KERNEL_DEBUG` prints refusals of programs that check.**
  `PG2` (`| _ => apart n`) and `PL` (`| _ => x + 1` with `x: T n`) both
  print `kernel refused (not yet declared): E-TYPE-MISMATCH` and then
  check. Some trial declaration under a catch-all is refused and
  recovered from; this lane didn't find which. It is harmless, but it
  is kernel work thrown away on every such arm, and it makes the debug
  output mislead whoever reads it next. Worth a short look (which trial,
  and whether it can know not to try).
- **The messages for gap 2 mislead.** `PB` reports "expected `g n + 0 =
  1`, but this has type `1 = 1`" at `arithmetic`, and `PE` blames the
  first, innocent `let`. Moot for marks once fixed.
- **Workaround until then [probed for `PG3` and `PI` only]:** a proof
  written as a plain term (`byComputing`) isn't lifted and checks in
  place; a tactic's proof under a catch-all that leans on the mark has
  no in-place form, so it needs a top-level lemma taking `n ≠ 3`.

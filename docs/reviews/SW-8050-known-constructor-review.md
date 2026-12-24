# Review: `cases` closes a case by a known constructor (SW-8050)

Reviewed: ae491aa381 and its hash snapshots 74bc09bbe9, 24 Dec 2026. Compared
with the batch 43 compiler and library. Probes: [SW-8050-probes](SW-8050-probes/).

**Verdict: merge after fixes.** The proofs it writes are sound and the kernel
accepted every one tried. But it runs too early and without a limit, so two
kinds of program that checked before are now refused. Both have the same small
fix: run the step later, and bound its work.

## Findings, by cost to a user

### 1. A costly fact now stops the declaration (must fix)

`by_known_value` computes every equation in scope to its normal form, before
`cases` tries a hypothesis of the goal's type or `then t`. An equation `e =
True` counts as a known value itself, so one ordinary `Bool` fact is enough:

```
theorem noKnown ∀ (h: Bool → Bool) (n: Nat) (fact: h (slow 60 True) = True) (given: n = 5): n = 5 := cases
```

| probe | before | now |
|---|---|---|
| `slow-alone`, one fact, `given` is the goal | checks | `E-RESOURCE`, recursed too deeply |
| `slow-argument`, the fact doesn't mention the known value | checks | `E-RESOURCE` |
| `slow-variable`, `x = Some 1` and `cases then given` | checks | `E-RESOURCE` |
| `slow-known`, costly only with the value put in | checks | `E-RESOURCE` |
| `realistic`, a limit of 5,000,000 from a setting, and a fact that counts to it | checks | `E-CASES-BUDGET` |

`KNOWN_READ_BACK_NODES` caps the size of the term read back, not the work of
computing it. Nothing caps `eval` of the fact with the constructor put in. Both
errors are fatal, so no other closer or second try follows.

What should happen: these check, as before. Running out in this step means "no".

### 2. An unknown that `then` settled is left unsolved (must fix)

```
theorem viaThen ∀ (g: Nat → Option Nat) (n: Nat) (known: g n = Some 1) (fact: (g n).isNone = True): ∃ (m: Nat) => m = five :=
  Witness _ (cases then (byComputing: five = five))
```

Before, `t` ran and settled `m`. Now the case closes without looking at the
goal, and `Witness _` is `E-UNSOLVED` (`unknown`, two theorems). The older
contradiction closer does the same with `False = True` in scope
(`unknown-old`), so the behaviour isn't new, but it now reaches programs that
checked.

What should happen: `t` goes first. `cases_start` already declines its last
tries where the goal holds an unknown, for this reason.

### 3. No cap on hypotheses times equations (should fix with 1)

Every known value is tried in every equation, at every case, and each `e =
True` is on both lists. Most of that work isn't counted as steps, so the
20 million limit doesn't bound it.

| probe | steps before | steps now | elaboration before | now |
|---|---|---|---|---|
| `grow40`, 40 known values, 40 small facts | 129,218 | 147,038 | 13 ms | 59 ms |
| `growbig`, 30 known values, 30 larger facts | 3,241,781 | 4,150,171 | 781 ms | 2,564 ms |

The times are single runs on a loaded machine: read them as a direction only.

### 4. The documentation doesn't say what stays open (small)

`docs/syntax.md` and the proving guide are true about what closes. Neither says
that one known value is put into one fact, once. With `f (g n) = Red`, `g n =
None` and `f None = Blue`, `cases` fails (`under` in `shapes`; also
`ctorMentions` in `kernel`). Add a row to "What it never does": "put one fact
into another, and the result into a third: `rewrite value at known then
cases`". That remedy is suggested, not run. The clause in the "Close" step of
`docs/syntax.md` is also a 50-word aside in an already long sentence; the
example `x = Some v` beside `x.isNone = True` alone would do.

### 5. `cases then ?` no longer reports its goal in such a case (note)

`hole` in `kernel`: the case closes before `?` is reached. That is what the
older contradictions do. Running after `t` (below) restores the report.

## Suggested fix

1. Move the call from `node_closers` to the start of `node_splits`, just before
   the search for a split. A hypothesis, `t`, a pair and a substitution then
   close what they closed before, with the same proofs. It loses no benefit the
   ticket asks for: the point was not to split a value already known. It should
   also cost little on the facts themselves, because there `cases` already
   computes them to normal form: `slow-later` fails before and after the change.
   Named splits (`cases b`) go through `named_rest`, which needs the call too
   (`inNamed` in `shapes`).
2. Run the search under `Budget::attempt` or `limited_work`, and take running
   out as "no". `limited` alone isn't enough: it catches steps, not depth, and
   `slow-known` runs out of depth.
3. Skip it where `holds_unknown(goal)`.
4. Cap the pairs tried.
5. Add `slow-alone`, `slow-known` and `unknown` as accept examples.

I haven't built this: the claim that nothing is lost is from reading the code.

## The questions

1. **Can it refuse or change what checked?** Yes, findings 1 and 2. Otherwise
   no trouble found. `%known` is bound only while the refutation is built and
   then reset, so it reaches no goal display, `rewrite` or `t`. The 60 accept
   examples named `cases-*` that are on both sides, and the new one, check. The
   48 reject examples with `cases` in their name give the same output, except
   `cases-step-budget`, whose baseline run hit my 30 s limit; run again, it
   gives the same error code at the same place. `lint` reported nothing on
   `cases` with a hypothesis, a `t` or a named split that is no longer needed,
   before or after. An arm the user writes is outside `cases` and unaffected.
2. **A badly typed motive.** The test is the kernel's `check_type` on the
   motive; an error that isn't fatal means "go on". `dependent` has eleven
   theorems with types that depend on the known value (a computed type, an
   indexed vector, a proof about the value inside the fact): none gave an error
   or a kernel refusal. The fact is evaluated with the constructor before that
   check, on a term that may be badly typed. I found no way to make that fail,
   since what is left of the wrong type is a variable, but checking first is
   safer and costs only the check. When it declines, `cx.reset` runs on both
   paths and leaves nothing in scope.
3. **A proof the kernel refuses.** None found, in about 45 theorems: both
   directions of both equations, nested and peeled constructors, numbers,
   polymorphic types, `Ordering`, match arms that refine a variable, shadowed
   names, opaque definitions, facts under a lambda, and values of 2^40 nodes
   that share their parts (`huge`).
4. **Cost.** Steps for the declarations in the `cases-*` examples:
   150,300,307 before, 151,477,292 now, 0.8% more, leaving out the new example.
   77 of 280 took more, 10 by over 5%, the most 12% (`cases-readings`,
   `notSame`). `returningShrinks` in the new example fails after 42,039,349
   steps before and is proved in 233,007 now. The library-loans project with the
   library it uses: 282,184,581 to 283,872,788, 0.6% more;
   `Std.Sql.Table.change` 1.7% and `Std.Sql.Table.set` 6.8% more. Growth and
   the missing cap are finding 3.
5. **The hashes.** I printed types and proofs with both compilers. In all three
   files every type is the same, and the proofs differ only in the cases closed
   the new way, `let known := fact1 transported along fact2` and its refutation
   in place of a substitution and its refutation. `noneOfThem.%match3` and the
   three theorems that call a helper move only because the helper did.
6. **The documentation.** Finding 4.
7. **A simpler place?** Not the older closer: `by_contradiction` is also used by
   `auto` and by `close_by_hypotheses`, and looks only at equations as they
   stand. One more rewriting step there is this same code, run in more places.
   The simplification available is the other way round: `e = True` beside `e =
   False` is a special case of the new step, so `bool_clash` could go for
   `cases` once the new step is bounded, at the price of moved hashes. The
   transport and its motive check also repeat what `rewrite … at` does; sharing
   that is worth a look, not a condition.

## Not done

No test suite, hash test, audit, AoC or roguelike check. The snapshots in
74bc09bbe9 weren't re-recorded. I didn't check whether any program in the
repository outside library-loans and the `cases` examples hits findings 1 or 2.

## What was done (lane/SW-8050-fixes)

Written by the reviewer, so it needs another reader. "Before" is batch 45.

- **Place.** The step runs before the search for a split, after a hypothesis,
  `then t` and the pair of proofs, and in `named_rest` for named splits.
- **Limits.** 200,000 steps, 10,000 frames and 100,000 nodes a case, 2 million
  steps a try, and 1,000 pairs of a known value and an equation that mentions
  it. Running out means "not closed this way". The steps are the step's own and
  don't count towards the 20 million of `cases`, so a proof near that limit
  can't go over it for this. Two things still end the declaration, as for every
  attempt in the elaborator: its stack and its deadline.
- **Work that wasn't counted.** Each fact is walked once for all known values.
  Each node visited and each comparison made is now charged as a step.
- **Unknowns.** Nothing is closed while the goal holds one.
- **Hashes.** The three examples that moved in 74bc09bbe9 are back to batch 45's
  hashes, and no other `cases-*` example moved: only the new examples are new.
- **`bool_clash` stays.** The new step would lose proofs: `clash` has
  `boolLarge` (a value of over 2,000 nodes) and `boolUnknown` (a goal with an
  unknown), which `bool_clash` closes, and the same two about an `Option`,
  which stay open.

| steps | before | after | change |
|---|---|---|---|
| `cases-*` examples, without the new ones | 150,973,214 | 155,699,613 | +3.1% |
| library-loans and its library | 273,050,750 | 275,759,917 | +1.0% |
| `Std.Sql.Table.change`, the most in number | 62,133,625 | 64,332,465 | +3.5% |
| `grow40` | 129,218 | 218,910 | +69% |
| `growbig`, 30 by 30 | 3,241,781 | 4,908,053 | +51% |

These are higher than the first version's in the tables above, in part because
work that went uncounted there is counted here.

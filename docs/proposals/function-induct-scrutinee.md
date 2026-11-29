# Proposal: `f.induct` gives every recursive call a hypothesis, scrutinee and condition calls too

**Status:** draft 1, 29 November 2026. Ticket SW-5172 (Fable, paper), answering
D3807 for SW-5170 (scrutinee hypotheses) and SW-5171 (splitting a `match` on
several expressions), both from SW-2877. A design note only: nothing in the
compiler changes. One question for Matt, in [§6](#6-question-for-matt).
Written against `main` at `02b865a2f`.

Related: [functional-induction.md](functional-induction.md) (D3697, G1 and
G2), [match-induct-friction.md](match-induct-friction.md),
[function-equations.md](function-equations.md) (`f.eqK`; "A `match` on several
expressions (SW-1074)").

Claims are marked **[read]** (the file and line named), **[lane]** (reported
by the SW-2877 lane, which ran it; not re-run here, since a paper lane runs
nothing), **[fetched]** (Lean's source on GitHub `master`, read on 29 Nov 2026
through a fetch tool that quotes passages; not run in Lean), **[sketch]** (a
statement written out by hand for this note, not generated) and
**[estimated]**.

## In plain words

**The problem.** Induction along a function (`f.induct`, `match induct`) is
meant to hand you, in each case, one fact for every place the function calls
itself. Today it leaves out a call that is the thing being matched on, or an
`if`'s condition:

```
def count: List Nat → Option Nat
  | [] => None
  | [x, ..rest] =>
    match count rest with          -- this call gets no hypothesis
      | None => Some x
      | Some n => Some (n + 1)
```

So `count` gets no principle at all (since SW-2877 it at least says why), and
`readPackets` (2021 day 16) gets one that is missing the fact about its
sub-packets: the one fact `readPacketsSound` needs, which is why that proof is
written as 180 lines of hand recursion
(aoc/src/Aoc/Year2021/Day16/Proofs/Sound.sw:156-300, with
`readPacketsSound Filling …` at :234 for exactly the call the principle
omits) [read]. The same call written one step away from tail position
(`1 + (match count rest with …)`) *does* get its hypothesis today
([§1.2](#12-todays-rule-is-an-accident-of-position)): the rule depends on
where the `match` sits, not on what the function does.

**The change.** One rule: **a case has one induction hypothesis for each
distinct recursive call made on the way to it**, wherever the call is written:
in the right side, in a `match`'s scrutinee, or in an `if`'s condition. This
is what Lean does. Then teach the generator to split a `match` on several
expressions (`match hexDigitBits char, transmissionBits rest with`), whose
cases' premises the equations already fix.

**What it should do.** `count`, and every function shaped like it, gets a
principle; `readPackets.induct` becomes strong enough to prove
`readPacketsSound`; `transmissionBits` and `sumMagnitudes` get principles
after the second step. Nothing provable with today's principles stops being
provable, with one exception class named in [§2.3](#23-what-a-costs). We would
know by: the statements in [§5](#5-the-trust-check) reading as written there,
and one existing AoC theorem re-proved by `match induct` with its statement
unchanged.

## 1. What is there now

### 1.1 Where hypotheses come from

`induct_cases` builds each case from a branch of the definition: the binders
(the arm's variables, then one premise per split the branch goes through,
such as `count rest = Some n` or `c = True`), and the right side `cur`. The
induction hypotheses are collected from the right side only:
`calls(g, d, &cur, …, &mut ihs)` (crates/elab/src/equations/induct.rs:1043-1044)
[read]. A call in a premise is seen (the comment at :1051-1055 says so) but
only has its decrease mark removed. `make_induct` then gives up if no case has
a hypothesis, with SW-2877's reason when a premise holds a call (:1102-1117)
[read].

### 1.2 Today's rule is an accident of position

`calls` walks a right side's subterms. A `match` that is *not* in tail
position is a call of its lifted helper with the scrutinee as an argument, and
`calls` walks every argument (induct.rs:335-340 for a helper that recurses,
:350-355 for any other application) [read]. So in

```
1 + (match count rest with | None => 0 | Some n => n)
```

`count rest` already gets `ih: motive rest (count rest)`, in every case, with
no condition. Only when the `match` or `if` is in tail position, and so
becomes a split of the case rather than a term in it, is the call dropped. No
design decision says that: functional-induction.md and D3697 are about
overlapping guards (G1) and calls *inside* a non-tail `match`'s alternatives
(G2), and the header of examples/accept/function-induct-call-in-scrutinee.sw
("only the alternative's call gets an induction hypothesis") records what
SW-2876 built, written when the bug being fixed was a kernel refusal
[read: docs/reviews/SW-2876-induct-marks-review.md:113-118]. Confidence that
the non-tail case behaves as read: high from the code, not run.

### 1.3 What Lean does

Lean's `f.induct` gives a hypothesis for a recursive call in a condition or a
scrutinee, available in every branch below it [fetched]:

- **`if`**: `buildInductionBody` runs `foldAndCollect … c` on the condition
  *before* entering either branch (`let c' ← foldAndCollect oldIH newIH
  isRecCall c`, then `withLocalDecl `h .default c' fun h => M2.branch do …`);
  hypotheses collected before a `branch` stay visible inside it
  ([FunInd.lean](https://github.com/leanprover/lean4/blob/master/src/Lean/Meta/Tactic/FunInd.lean),
  `buildInductionBody`, the `ite` case).
- **`match`**: the matcher case calls `matcherApp.transform … (onParams :=
  (foldAndCollect oldIH newIH isRecCall ·))`, and `transform` documents
  "`onParams` is run on each parameter and discriminant" and has `let discrs'
  ← matcherApp.discrs.mapM onParams`
  ([MatcherApp/Transform.lean](https://github.com/leanprover/lean4/blob/master/src/Lean/Meta/Match/MatcherApp/Transform.lean)).
  Each alternative then runs under `M2.branch`.
- **Duplicates are removed**: `deduplicateIHs`, "Because of term duplications
  we might encounter the same IH multiple times. We deduplicate them (by
  type, not proof term) here."
- Unused hypotheses are not pruned: a case gets them whether or not a proof
  would want them.

So D3697 ("Lean-style") already points this way; Stitchwort differs from Lean
here only by omission. One real difference remains: Lean's motive is over the
arguments only, Stitchwort's also takes the result
(functional-induction.md §2), which matters for [§2.2](#22-designs-compared)'s
option C.

## 2. Scrutinee and condition calls (SW-5170)

### 2.1 Is the patched principle sound, and does it say what `.induct` promises?

**Sound: yes, by construction.** `f.induct` is a theorem the kernel checks
(induct.rs:39-54). A hypothesis added to a case is proved, in the generated
proof, by a recursive call of `f.induct` at the call's arguments; the kernel's
termination check (structural) or the definition's own decrease proof
(`decreasing`) must accept that call, or the principle isn't made
(induct.rs:900-915 records "the kernel refused the generated proof"). The lane
saw both kinds accepted: `count.induct` and the `decreasing`
`readPackets.induct` [lane]. No generator bug here can make a false principle
exist.

**Says what it promises: yes.** The promise (docs/syntax.md:1554-1562) is one
case per equation, with the equation's variables and hypotheses, the motive at
the left side and the right side, and "an induction hypothesis for each
recursive call". The patched `count.induct`

```
motive [] None
→ ((x) → (rest) → count rest = None → motive rest (count rest) → motive [x, ..rest] (Some x))
→ ((x) → (rest) → (n) → count rest = Some n → motive rest (count rest) → motive [x, ..rest] (Some (n + 1)))
→ (x: List Nat) → motive x (count x)
```

[lane] is that: each case has its equation's binders unchanged, then `motive
rest (count rest)`, which is the motive at the one recursive call `count`
makes to reach that case, then the conclusion as before. And the new
principle is never logically weaker than the old: a case with an extra
hypothesis is easier to prove, so anything the old principle proved, the new
one proves by ignoring the hypothesis.

The patch as written has **one defect to fix before it is the end state**:
duplicates. It collects a hypothesis from every premise that mentions the
call, then again from the right side. So:

- `settle`'s `Some` alternative (`match settle rest with | Some _ => settle
  rest`) would get the same `motive rest (settle rest)` twice, as `ih1` and
  `ih2`;
- a catch-all alternative, whose premises are one "didn't match" fact per
  earlier alternative, each mentioning the scrutinee, would get one copy per
  earlier alternative.

The fix is Lean's: drop a hypothesis whose statement is the same as an
earlier one in the case ([§2.4](#24-calls-i-made)).

### 2.2 Designs compared

**A. Every call on the way to the case, duplicates removed (recommended).**
The patch plus de-duplication. A scrutinee or condition call's hypothesis is
in every case below that split, because the call runs before the branch is
chosen. Stated with the call folded, `motive rest (count rest)`, next to the
premise that says what the call returned (`count rest = Some n`).

**B. A hypothesis only where the case's own premise is an equation on the
call's result.** `count`'s `None` and `Some n` cases get it; a catch-all
alternative (premise `∀ n, count rest ≠ Some n`), an `if count rest == None`,
and a call buried in the scrutinee (`match (count rest).map f with`) would
not. This is a second rule about position, replacing the one being removed.
It saves nothing: an unused hypothesis costs a `_`, while a missing one sends
the user back to hand recursion, which is the bug. A catch-all case is just
where the hypothesis is needed most, since the premise there says little.
Rejected.

**C. As A, but state the hypothesis with the result filled in**: `motive rest
(Some n)` in the `Some n` case, `motive rest None` in the other. Shorter to
use when the motive is about the result alone. But it only exists when the
premise is an equation on the whole call (not for a catch-all, a condition or
a buried call), so it needs B's distinction again; it no longer matches a
right-side call to the same arguments, so `settle`'s `Some` case would show
two different-looking facts that mean the same; and `settleNone`'s case,
closed today by `ih` alone, would need a rewrite. With A the user gets C's
form by `rewrite some at ih`. Lean has no such choice to make (no result in
its motive). Rejected, as my call.

**D. Leave scrutinee calls without hypotheses, and only do the
several-expression split.** Then the split is pointless: `transmissionBits`
and `sumMagnitudes` call themselves only in the scrutinee, so they would
still get nothing. This is today plus SW-2877's message.

### 2.3 What A costs

1. **A binder to write.** A proof applying `f.induct` by position gains an
   argument in each case below a scrutinee call (`x rest shorter none =>`
   becomes `x rest shorter none ih =>`). In `match induct` it is one more
   name in the context, unused if unwanted.
2. **`ih` becomes `ih1`, `ih2`** in a case that had one hypothesis and gains
   a different one (syntax.md:1557: "`ih` (`ih1`, `ih2`, … for several)").
   The scrutinee's comes first: it runs first, and the existing rule is
   already "an inner call first".
3. **The motive can gain a parameter.** The leading parameters "every
   recursive call passes on unchanged" are taken once, outside the motive
   (induct.rs:1122-1124). A scrutinee call that changes one of them was not
   counted; now it is, so that parameter moves into the motive. The old
   statement was true but its motive was too narrow to use the new
   hypothesis; the new one is the right statement.
4. **A principle that exists today can stop being made.** A recursive call
   whose arguments depend on a binder it is under (a lambda given to
   `List.all`) has no stated hypothesis and makes the whole principle fail
   with a reason, when it is in a right side (induct.rs:288-300). The same
   call in a scrutinee is silently ignored today, so the principle exists,
   incomplete. Under A it is refused with that reason. I think refusing is
   right (the principle would otherwise claim to cover a call it doesn't),
   and it is the only way A removes anything. How many definitions: not
   known, see [§7](#7-not-covered).
   **As built (SW-5170):** kept, not refused, as the orchestrator's call
   (29 Nov 2026, docs/reviews/SW-5170-induct-scrutinee-review.md §4): such a
   premise adds no hypothesis and the principle is still made. Its case
   then asks for less than the rule gives, so it is weaker, never false, and
   no principle made before is lost. docs/syntax.md says that such a call
   adds none. The same call in a right side still refuses the principle.
5. No cost in trust or checking: each hypothesis is one more recursive call
   in a proof term the kernel checks anyway.

### 2.4 Calls I made

- **Folded form** (`motive rest (count rest)`), as every hypothesis is stated
  today (option C rejected above).
- **Order**: hypotheses from the splits' premises, in the order the splits
  happen, then the right side's. All still after the equation's binders, so a
  case can keep passing its binders straight to `f.eqK`.
- **De-duplication is one rule for all hypotheses**, not a special case for
  premises: within a case, a hypothesis whose whole statement (its `under`
  binders and its motive application) is convertible to an earlier one's is
  dropped; the first is kept, with its decrease proof. This also merges two
  right-side calls with the same arguments (`f rest ++ f rest` gives one `ih`
  where today it gives `ih1` and `ih2`), which is Lean's behaviour and avoids
  a rule that reads "premise calls merge with right-side calls but right-side
  calls don't merge with each other".
- **SW-2877's skip reason goes**: no definition can then have calls "only in
  a scrutinee" and no hypotheses. The silent `skip("")` stays for a call that
  is only inside a proof.
- **The header and proof of
  examples/accept/function-induct-call-in-scrutinee.sw are rewritten** to the
  new rule; its `none` case takes `ih`.

### 2.5 The two existing principles and their users

**Nobody uses either.** `grep` for `settle.induct`, `readPackets.induct` and
`match induct (readPackets`/`(settle` over the repo finds one use: the example
file's own `settleNone` (examples/accept/function-induct-call-in-scrutinee.sw:20)
[read]. No proof in `aoc/`, std, `tools/` or `games/` changes.

- **`settle.induct`** [sketch]: case `eq2IfTrueNone` gains `ih: motive rest
  (settle rest)`; case `eq2IfTrueSome` is unchanged (its right side's call
  already gave that hypothesis; the duplicate is dropped); `eq1` and
  `eq2IfFalse` unchanged. `settleNone`'s third line becomes `(x rest shorter
  none ih => byComputing)`.
- **`readPackets.induct`** [sketch]: every case below `match readPackets
  Filling (BitReader.of inside) with` gains `motive Filling (BitReader.of
  inside) (readPackets Filling (BitReader.of inside))`, and every case below
  `match readPackets (Packets count.value) after with` gains `motive (Packets
  count.value) after (readPackets (Packets count.value) after)`: that is the
  `None` case, the `operatorOf … = None` case, and both branches of `if
  shorterAfter`. The two cases ending `andThen packet (readPackets later
  following)` then have `ih1` (the sub-packets) and `ih2` (the packets
  after), where today they have only `ih`. `wanted` was already not a fixed
  parameter, so the motive keeps its shape.

Other definitions with a tail-position scrutinee or condition call change in
the same way; the lane reported these two for the files it checked, and the
full list comes from the measurement in [§5](#5-the-trust-check).

## 3. A `match` on several expressions (SW-5171)

### 3.1 The premise is already decided: it is the equation's

The brief asks what the "earlier alternative didn't match" premise should be
for `match e1, e2 with`. A case of `f.induct` takes its equation's variables
and hypotheses, unchanged and in order, so that a proof can pass them to
`f.eqK`. The equations for these matches exist since SW-1074
(function-equations.md:1409-1446; built at
crates/elab/src/equations.rs:4195-4290) [read]:

- an alternative with a pattern: one premise on the tuple, `isAlt1: (e1, e2) =
  (p1, p2)`; a `_` component is a variable of the case, named `fst` or `snd`;
- an alternative that is all catch-alls: no `isAlt`; one premise per earlier
  alternative, **curried, one equation per expression**: `notAlt1: (vars) →
  e1 = p1 → e2 ≠ p2`.

So for `transmissionBits`, with A, the principle is [sketch]:

```
transmissionBits.induct (motive: List Char → Option (List Bool) → Prop)
  (eq1: motive [] (Some []))
  (eq2Alt1: (char) → (rest) → (bits) → (more) →
     (isAlt1: (hexDigitBits char, transmissionBits rest) = (Some bits, Some more)) →
     (ih: motive rest (transmissionBits rest)) →
     motive [char, ..rest] (Some (bits ++ more)))
  (eq2Alt2: (char) → (rest) →
     (notAlt1: (bits) → (more) → hexDigitBits char = Some bits → transmissionBits rest ≠ Some more) →
     (ih: motive rest (transmissionBits rest)) →
     motive [char, ..rest] None)
  : (chars: List Char) → motive chars (transmissionBits chars)
```

`sumMagnitudes` is the same with `add x y`. No new statement form is invented;
SW-5171's ticket text (`∀ … => e1 = p1 → e2 ≠ p2`) is this.

### 3.2 The change: how the proof splits

Today `induct_split`'s `Step::Helper` arm refuses more than one column
(induct.rs:1565-1567) [read]. For one scrutinee it splits the expression by
its type's hidden lemma (`f.induct.%splitN`, giving `e = C fields`), then
walks the alternatives' patterns field by field (`alt_descend`, :2066), builds
each alternative's `e = pattern` from the splits by `J`, and proves each
"didn't match" premise where the value and the earlier pattern differ in a
constructor (`alt_refute`, :2237).

Two designs:

**S1. Split the tuple.** Treat `match e1, e2` as `match (e1, e2)`: split the
tuple by `Pair`'s lemma, then its fields. It reuses the walk whole, but the
all-catch-all premises are per expression (`e1 = p1 → e2 ≠ p2`), and getting
`e1 = …` back out of `(e1, e2) = (v1, v2)` needs a projection step per
premise; and each case would go through a `Pair` split that the definition
never made.

**S2. Split each expression in turn (recommended).** The columns are the
fields of a virtual root: split `e1` by its type's lemma, then below each
constructor the next column or field the first agreeing alternative has a
constructor at, exactly the existing order rule (induct.rs:56-66). At a leaf
there is one equation per column, `e1 = v1`, `e2 = v2`. Then:

- `isAltK: (e1, e2) = (p1, p2)` is built from the column equations by one `J`
  per column (the step already carries the tuple's types, `col_tys`,
  equations.rs:1052-1055);
- a curried `notAltJ` is proved at the first column whose value differs from
  the earlier pattern in a constructor, from that column's equation;
  `alt_refute` today reads only the one-equation form (`hyp_parts`,
  induct.rs:2791) and is generalised to several premises. The definition's
  own arms already have this multi-equation shape (`Hyp::Overlap`'s `eqs`,
  proved by `refute`, :2994), so the pattern exists in the file.

**Size** [estimated, from reading the two functions and G2's lane SW-4262]:
150 to 300 lines in induct.rs, none in equations.rs, none in the kernel. An
Opus lane of 60 to 90 minutes with its examples and docs. It is generation of
kernel terms, so it gets an Opus review (D2364). The limits that exist for
one scrutinee carry over with their reasons (an indexed family, a number
literal above 64, a pattern that differs from an earlier one only at a type
parameter); those that SW-1074 left without equations (`match h1: a, h2: b`,
a helper variable whose type mentions a scrutinee) stay without a principle,
with the equation's reason. Nothing is narrowed: every definition that gets a
principle today keeps the same one through this step.

Unknown until tried: whether "`rd != depth`: a lifted `match` is below a
split of its own" (induct.rs:1670-1672) bites when the second column's split
sits under the first's. If it does, the lane lifts it for columns of one
`match` or reports it; it must not ship a principle for some several-column
matches and a vague refusal for the rest without saying which.

**As built (SW-5171):** S2. The columns are the fields of a root node that is
never split itself (`ROOT` in induct.rs), so `alt_descend` splits them by the
order rule unchanged, and all of one `match`'s splits happen in one step:
`rd != depth` doesn't arise. A one-expression `match` goes through the same
code with its expression split first, as before, so its proofs are the same
terms. Three things the note didn't foresee:
- a `_` column's variable can be bound after the pattern's own variables
  (`(fst, [a])` binds `a`, then `fst`), so each alternative records the order;
- an overlap premise about such a variable (`fst ≠ [a]`) is an untyped
  equation, which the proof types from the variable before putting a
  constructor's value in its place;
- a catch-all's premise lists its equations in whatever order the helper has
  them (`x = 0 → [x].head = Some b → …`), so each is matched to its column by
  its term, and the one refuted is the first, from the last, whose value
  differs from its pattern in a constructor.

## 4. Order

Scrutinee hypotheses first (stage 1), then the split (stage 2). The other
order would produce `transmissionBits.induct` with no hypotheses, which is
refused as "not recursive". Stage 2 does not depend on any open decision.

## 5. The trust check

The kernel guarantees each principle is true. It does not guarantee it is the
one users expect: a hypothesis at the wrong arguments that still happens to
be a legal recursive call (two tails of the same type swapped), a hypothesis
missing from one case, or a duplicate. So, one check in three parts, for the
stage 1 lane, read again by the reviewer:

1. **Whole statements pinned, not substrings.** In
   crates/driver/tests/proofs/function_induct.rs (replacing
   `calls_only_in_a_scrutinee_are_recorded`, :516), assert the *entire*
   generated statement, by equality, of:
   - `count.induct`: the text in [§2.1](#21-is-the-patched-principle-sound-and-does-it-say-what-induct-promises);
   - `settle.induct`: `eq2IfTrueNone` has `ih`; `eq2IfTrueSome` has exactly
     one hypothesis, named `ih`, not `ih1`/`ih2`;
   - a catch-all probe (`match count rest with | Some n => … | _ => …`): the
     catch-all case has exactly one hypothesis;
   - a condition probe (`if count rest == None then … else …`): both
     branches have it;
   - **a swap probe**, the one that catches an index slip: two parameters of
     the same type, the scrutinee call swapping them and changing a leading
     parameter, below an earlier split that binds variables of that type:
     ```
     def weave (k: Nat): List Nat → List Nat → Option Nat
       | [a, ..restA], [b, ..restB] =>
         if a ≤ b then
           match weave (k + 1) restB restA with
             | None => None
             | Some n => weave k restA restB
         else None
       | _, _ => Some k
     ```
     (a sketch: the swap isn't structural, so the lane gives it `decreasing`
     on the two lengths' sum). Expected in the `Some n` case: `ih1: motive
     (k + 1) restB restA (weave (k + 1) restB restA)`, `ih2: motive k restA
     restB (weave k restA restB)`, and `k` a parameter of the motive, not a
     fixed prefix.
2. **Each read against the rule by a person.** The reviewer reads those five
   statements and `Aoc.Year2021.Day16.readPackets.induct` (from `stitchwort
   doc`) against one sentence: *each case has one hypothesis for each distinct
   recursive call the definition makes before reaching that case, at that
   call's arguments, and no other.* For `readPackets` that means counting, per
   case, the `readPackets` calls on the source path to it
   (Day16.sw:152-206) and matching [§2.5](#25-the-two-existing-principles-and-their-users).
3. **Used, not just stated.** A theorem that cannot go through without the
   new hypothesis at the right arguments: for stage 1, `count xs = Some n → n
   ≥ xs.length`-style fact proved by `match induct (count xs)` using `ih`
   directly; for stage 2, `sumMagnitudesSound`
   (aoc/src/Aoc/Year2021/Day18/Proofs/Answers.sw:115) re-proved by `match
   induct` **with its statement untouched**.

And one measurement, for Overmind or the verifier, not the lane (a
whole-project run): the ignored counts `the_librarys_inducts` and
`a_projects_inducts` (function_induct.rs:664, :682) before and after stage 1.
Expected: more principles made, **none lost**. Any principle lost is
[§2.3](#23-what-a-costs) item 4 and is listed by name in the lane's report;
every std principle whose hash changes is read as in part 2.

## 6. Question for Matt

**D3810: should `f.induct` give a hypothesis for every recursive call on the
way to a case, including one in a `match`'s scrutinee or an `if`'s
condition?** [rec: yes, design A]

- *The problem.* A function that matches on its own recursive call (`match
  count rest with …`) gets no induction principle, and `readPackets`'s is
  missing the fact about sub-packets, so those proofs are written by hand
  recursion. The same call written just outside tail position already gets
  its fact; the gap is an accident, not a decision.
- *The change.* One rule: one hypothesis per distinct recursive call made
  before the case is reached, the same fact never listed twice. This is what
  Lean's `f.induct` does, which D3697 chose as the model.
- *What it should do.* `count`-shaped functions get principles;
  `readPackets.induct` can prove `readPacketsSound`; with the follow-up split,
  `transmissionBits` and `sumMagnitudes` get theirs. Cost: cases gain a
  hypothesis to name or ignore, some `ih` become `ih1`/`ih2`, and a function
  whose scrutinee call sits under a lambda loses a principle that was
  silently incomplete. No existing proof in the repo uses the two principles
  known to change. The kernel checks every generated principle, so the risk
  is a surprising statement, not a false one; §5 is the check for that.

Nothing in §3 is Matt's: the several-expression premises were fixed by
SW-1074's equations, and the split is proof generation.

## 7. Not covered

- **Nothing was run.** The statements in §2.5 and §3.1 are written by hand
  from the code and the lane's report. Whether the non-tail case of §1.2
  behaves as read, whether the tuple form `match (a, b) with` gets a
  principle today, and how many definitions change or lose a principle
  (§2.3 item 4) need stage 1's tests and the Overmind count.
- **Lean was read, not run**, and through a tool that quotes passages; a
  six-line Lean file with `count` would confirm it in a minute, in a lane
  that may run things.
- `walk` (named on SW-5171) was not looked at: I don't know which definition
  the ticket means.
- Hypotheses for a call under a binder (`List.all (c => f c) children`, G4 in
  functional-induction.md) are out of scope and unchanged.
- `match induct`'s own code (crates/elab/src/induct_match.rs) was not read
  beyond confirming it doesn't name `ih1`/`ih2` itself; I assume it takes
  hypothesis names from the principle's binders.

## Tickets to file

| # | Ticket | Model | What | Tests (named, by the lane) | Est. |
|---|---|---|---|---|---|
| 1 | SW-5170 | Opus | Design A from the SW-2877 patch (`option-a-2877.patch`), plus de-duplication (§2.4); remove SW-2877's skip reason; rewrite the two example files' headers and `settleNone`; induct.rs module doc, docs/syntax.md "Functional induction", guide ch. 10, function-equations.md as-built; re-record the affected hash snapshots | §5 part 1's pinned statements and part 3's theorem in `function_induct`; the two examples; `check` of `Aoc.Year2021.Day16` only | 45 min |
| 2 | (review) | Opus | Review of 1: §5 part 2, statement by statement (D2364) | none | 20 min |
| 3 | SW-5171 | Opus | The split S2 (§3.2); `bits` in examples/accept/function-induct-scrutinee-only.sw gets its principle; docs as in 1 | pinned statements of `bits.induct` and a three-column probe with a mixed `_` alternative; `stitchwort doc` of `transmissionBits` and `sumMagnitudes` | 60-90 min |
| 4 | new | Sonnet | `sumMagnitudesSound` and `runsDigits` (2021 day 16, Proofs/ReadsBack.sw:61) by `match induct`, statements unchanged; friction notes | `check` of those two namespaces | 30 min |
| 5 | new, optional | Sonnet | `readPacketsSound` by `match induct (readPackets wanted reader)`: the real test of §2.5, about 180 lines today | `check` of `Aoc.Year2021.Day16.Proofs.Sound` | 45 min |

Order: 1, 2, then 3; 4 after 3; 5 any time after 1. The before-and-after
principle counts (§5) go to Overmind around stage 1's merge.

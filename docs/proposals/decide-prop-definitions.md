# Proposal: deciding a `Prop`-valued definition arm by arm

**Status:** draft 1, 19 December 2026. Tickets SW-6966 (the arm-by-arm
decision of SW-6921 stops applying after an early-admission retry) and
SW-6964 (a top-level clause definition returning `Prop` isn't decided arm
by arm). A paper lane: code was read at `9d7550d031`, and the behaviour
claims marked *probed* were run with that commit's release binary on small
files, reproduced in the [appendix](#appendix-the-probes). Nothing was
built and no suite was run. Three decisions for Matt are in
[§8](#8-decisions-for-matt); [§7](#7-what-is-a-bug-fix-and-what-is-matts)
says which parts are bug fixes.

## 1. The problem

A function that returns a proposition can be used where a `Bool` test is
expected (`xs.filter big`, `if big o then …`) when something decides the
proposition. SW-6921 added one way: a `match` whose arms are propositions
is decided by deciding each arm.

```
def pick (xs: List (Option Nat)): Option (Option Nat) :=
  let big := match
    | Some n => n > 5
    | None => 1 = 2
  xs.find big
```

It works in exactly one situation: while the `match` is still a draft of
the body being elaborated. The same proposition in any other state is
refused. All of the following were *probed*:

| The proposition's definition | State at the use | Result |
|---|---|---|
| `let big := match …` in the same body | a draft (first attempt) | accepted |
| the same, after an unrelated failure later in the body forced a second attempt | admitted as `pick.%match1` | **refused** (SW-6966) |
| `def big: Option Nat → Prop` with arms, top level | admitted | **refused** (SW-6964) |
| `def big (o: Option Nat): Prop := match o with …`, top level | admitted, body a helper | **refused** |
| a local `def big: Option Nat → Prop` with arms, used in the same body | a draft of a local definition | **refused** |
| `opaque def big …` | admitted, body hidden | refused |
| any of these, with a hand-written `instance bigDecide (o: Option Nat): Decidable (big o) := match o with …` | | accepted |

**SW-6966, the serious one.** Appendix probes `NoRetryC` and `RetryC`
differ only in a line *after* the use: `RetryC` passes a local definition
to a function (`xs.minBy choices`), which fails the first attempt with
`E-LOCAL-DEFINITION`, and `local_retries` runs the body again with the
body's `match`es admitted (`Elaborator::preadmit`, SW-5107). On the second
attempt `big p` is `pick.%match1 p`, a call of a definition, not a frozen
metavariable, so `decide_match` returns `None` at its first test and the
user gets "`big` can't be used as a `Bool` test". The program is refused
because of code that has nothing to do with the test.

Two things about its nature, so it isn't over- or understated:

- It is not randomness. Elaboration is deterministic, so the same source
  always gives the same answer, and the check cache (keyed on source and
  on what was read) is not made wrong by it. What it breaks is locality:
  adding or removing an unrelated line elsewhere in a body flips whether
  the body is accepted, and the message blames the test.
- A pair is not affected (*probed*, `RetryB`): a `match` on a pair
  computes on a variable through the pair's projections once the helper
  is admitted, so the ordinary search decides `a < b`. Types with more
  than one constructor (`Option`, a program's own) are.

**SW-6964.** A named predicate is the natural way to write a test that is
used more than once, and it is refused where the anonymous `let` form is
accepted. The reason given on the ticket (the decision "would have to be
declared outside the lifting machinery") turns out not to hold: see §3.

## 2. How it works today

`auto::decide_from` (the decision search) ends with a call to
`decide_match::decide_match`. That function takes the proposition, checks
that it is a frozen metavariable applied to variables, finds the draft `D`
of the `match` it stands for (`plain_match_draft`: a body `match`, no
generalised scrutinee, no local definition, result `Prop`), and builds a
second draft `D′`:

- the same context, captures order and case splits as `D`;
- each leaf replaced by the decision of `D`'s leaf, found by the ordinary
  search in the leaf's context (the matched variable replaced by the
  constructor in the context's values and types, as the kernel does);
- goal `Decidable (?D vars)`.

`D′` is lifted beside `D` as another helper of the owner
(`owner.%matchN: (caps) → Decidable (owner.%matchM caps)`), and the kernel
checks it like any definition: in each branch the goal computes, by `D`'s
own tree, to `Decidable` of that branch's leaf.

So the decision is derived from the **draft** and decided in the
**draft's context**. Both are gone once `D` is admitted, early or
otherwise. That is the whole cause of every refused row in §1 except the
opaque one.

## 3. The end state

One rule, stated about the definition and not about its state:

> A proposition that is a saturated call `f args`, stuck because `f`'s
> body is a case tree on its parameters, is decided by a helper of the
> **using** declaration with the same case tree, each leaf the decision of
> `f`'s leaf, found **in the context of the use**. `f` is anything whose
> body the checker can see where the use is: a `match` or local
> definition still being drafted, a helper admitted early, or an admitted
> definition that isn't opaque there.

Three points make this the end state rather than a patch.

**The decision belongs to the use, so nothing is declared outside the
lifting machinery.** `xs.filter Shape.big` in `bigs` drafts
`bigs.%match1: (s: Shape) → Decidable (Shape.big s)`, a helper of `bigs`
like any other; `Shape.big` is untouched. This removes the obstacle
SW-6964 names.

**The leaves are decided at the use, so the answer doesn't depend on
whether the definition's own context survives.** This matters for
correctness of the fix, not only tidiness. A `match` helper takes only
the variables its body mentions. A decision can need more: in

```
def keep [a: Type] [eq: DecEq a] (xs: List (Option a)) (x: a) :=
  let isX := match | Some y => y = x | None => 1 = 2
  xs.filter isX
```

the leaf `y = x` is decided with `eq`, which the `match` doesn't capture
(read from the code, not probed). A decision derived in the admitted
helper's own parameters alone (`a`, `x`, the scrutinee) would find no
`DecEq a` and refuse after a retry what the draft route accepts. Deciding
in the use's context has `eq` in both states, because the use is always
inside the scope the `match` was written in.

**The source of the tree is the only thing that varies.** For a draft it
is the draft's body in the draft's context (today's code). For an
admitted definition it is the kernel body, `λ params. tree`, read through
the kernel's own visibility test, instantiated at the call: a parameter
whose argument is a variable of the use's context is that variable (so
the kernel's split on it is a split on a context variable, and the
context's types are refined as today); an argument that isn't a variable
becomes an extra variable of the draft that the call passes (`Draft::extra`,
the mechanism a generalised scrutinee already uses). The leaf walk
(`decide_tree`) is shared and unchanged.

What the rule does not cover, and says so by returning `None` (the
ordinary "nothing decides" error, with the hand-written instance as the
way out, which *probed* works today):

- a body that isn't a plain case tree on parameters with `Prop` leaves: an
  indexed split, a `decreasing` definition's wrapped body, a partial
  application;
- a recursive predicate (`allPositive: List Nat → Prop` with `x > 0 ∧
  allPositive xs`): its decision has to be a recursive definition, which
  is a design of its own (decision C). Until then the rule must refuse it
  at once, by checking whether the body mentions `f` or its group, and
  not by running the search to its depth limit;
- an opaque definition where it is hidden (decision B).

## 4. The options compared

**Option 1: a decision declared alongside the definition when it is
admitted** (`Shape.big.%decide`, registered as an instance).
**Option 2: derived at each use from the definition's tree** (§3).
**Option 3: reuse `D′`**: admit `D′` early with `D` and remember the pair,
so a later attempt maps `D`'s call to `D′`'s.

| | 1: alongside, at admission | 2: at the use (recommended) | 3: reuse `D′` |
|---|---|---|---|
| Fixes SW-6966 | only if the draft route is replaced too (`D′` drafted eagerly with every `Prop` `match`) | yes | only when the first attempt got as far as the use; a failure between the `let` and the use leaves no `D′` to reuse, so a second route is still needed |
| Fixes SW-6964 | yes | yes | no |
| Soundness | the kernel checks the decision's definition against `Decidable (f params)`; nothing trusted | the same: an ordinary helper, kernel-checked | the same |
| Independent of retries | yes, if eager | yes: the tree is the same term in both states and the leaves are decided in the same context (§5 gives the one narrow residue) | no: two routes that have to be kept equal |
| A leaf that needs an instance from the surroundings (`DecEq a`) | can't: the decision is closed over `f`'s parameters, so it would have to guess instance parameters to add | yes, when the use has it | as today |
| Cost | a search of every arm of every `Prop`-valued `match` and definition, used as a test or not; most are specs and never are. One per definition | a search of the arms per use; nothing when unused. A predicate tested in ten places is searched ten times and gets ten helpers | none new |
| Hashes | every `Prop`-valued definition's namespace gains a definition; std's hash snapshots all move | only declarations that gain a newly accepted use change; a no-retry SW-6921 use keeps its hash in stage 1 | none |
| Check cache | a use reads only the decision's type and (to compute) its body: clean | the use reads `f`'s body, so the read must be recorded as a body read (§6) | none |
| Opaque `f` | could give an opaque predicate a decision without showing its body, but `holds` then computes the body's truth through the decision, which leaks what `opaque` hides unless the decision is opaque too | follows visibility: no decision where the body is hidden, one under `unfolding f` | n/a |
| Silent failure | an arm nothing decides must give no decision and no error, at a place the user didn't ask for anything | the error is at the use, naming the arm (`Detail::undecided_arm`, as today) | as today |

Option 3 is the narrowest and is not an end state: it leaves two routes
and doesn't reach SW-6964. Option 1 is attractive for sharing, but pays
for every predicate that is never tested, can't use the caller's
instances, and reports failures where nobody asked. Option 2 is one rule
with one walk, and its only real cost (repeated search) is measurable and
has a later remedy that doesn't change what is accepted: remember, per
definition, a decision that used nothing from the use's context and share
it. That is stage 4, built only if stage 2's counts say so.

**Recommendation: option 2.**

## 5. Determinism, precisely

After stage 1, for a `let` of a `match`:

- *First attempt:* tree from the draft, leaves decided in the draft's
  context `Γ_D`.
- *After a retry:* tree from `owner.%match1`'s kernel body (the same
  tree, lifted), leaves decided in the use's context `Γ_use`.

`Γ_use` extends `Γ_D` (the use is in the `let`'s scope), so everything the
first route accepts the second accepts: the SW-6966 direction is closed.
The other direction is open only for a decision that needs a hypothesis
bound *between* the `let` and the use, which the retry route would see and
the draft route wouldn't. I did not construct such a case and did not
read the instance search closely enough to rule one out. Stage 3 closes it on principle by moving the draft
route's leaves to `Γ_use` as well, so both states run the same code on
the same inputs. It is separated because it changes the helper's captures,
and so the hash, of every existing arm-by-arm use, and because
substituting a draft's tree at a call needs care with the draft's unsolved
metavariables that stage 1 doesn't.

The term differs between the two states even in stage 1 (the decision
helper's parameters come from different contexts). That is not a
determinism problem: one source still gives one term. It does mean a
hash snapshot of a retry example is a separate snapshot.

Local definitions need the same pairing, in the other order. An admitted
local definition is a plain definition (`owner.big`), which the new rule
would accept, while a *drafted* local definition is excluded by
`plain_match_draft` today (*probed*: refused). Accepting one and not the
other would create SW-6966 again in reverse. So stage 1 applies only to
the owner's own early-admitted `match`es (`Preadmitted::matches`), and
stage 2 turns on admitted definitions and drafted local definitions
together.

Every accept example for this rule should exist twice: as written, and
with a retry forced after the use. The appendix's `choices` line is a
three-line way to force one.

## 6. Check cache and opaque definitions

- **The read of `f`'s body.** Under option 2 the using declaration's
  acceptance depends on `f`'s arms, in a way no conversion shows: the
  decision search reads the body as data. `decision_procedures` pauses the
  read recorder while it scans instances; the new code must not run under
  such a pause, and must read the body through the kernel accessor that
  records a body read. Stage 2 carries the test: change one arm of
  `Shape.big` to something nothing decides, check again with the cache
  warm, and `bigs` must be rechecked and fail. Without it the cache could
  keep an acceptance that a cold check refuses. In practice the helper's
  goal `Decidable (Shape.big s)` is unfolded by the kernel in every
  branch, which reads the body too; the test is there so that isn't
  relied on by accident. Stage 1 has no such risk: the helper is the
  owner's own.
- **New or removed instances.** A leaf's decision comes from the instance
  list, already recorded as `Ask::Deciders`. Nothing new.
- **Opaque.** The rule asks the kernel whether `f` unfolds here, the same
  test conversion uses, so `opaque def big` has no derived decision
  (today's behaviour, *probed*), and a declaration `unfolding big` has
  one. A user who wants an opaque predicate usable as a test everywhere
  writes its instance by hand, in the predicate's namespace, where they
  choose what it reveals.

## 7. What is a bug fix and what is Matt's

**Bug fix (orchestrator's call): stage 1.** After a retry, the owner's
own early-admitted `match` is decided arm by arm. It accepts exactly the
programs the first-attempt route already accepts (§5), for a state the
user can't see or control. No program accepted today is refused. Stage 3
(one route for both states) is also not a change of scope: it is the same
acceptance with the residue of §5 removed, and a hash change.

**Matt's: everything that makes a new kind of program accepted.** Top-level
definitions, local definitions and methods as tests (decision A, stage
2); whether opaque follows visibility (B); recursive predicates (C).

## 8. Decisions for Matt

Numbers to be assigned by the orchestrator.

**D____ (A): accept a named `Prop`-valued definition with arms as a test,
decided arm by arm? [rec: yes]**
The problem: `let big := match …` works as a `Bool` test and `def
Shape.big: Shape → Prop` with the same arms is refused; the user has to
write a `Decidable` instance that repeats the arms. The change: the rule
of §3 for any definition whose body the checker can see at the use
(top-level with arms, a body that is one `match`, a local definition, a
method), not recursive. What it should do: `xs.filter Shape.big` and `if
s.big then …` check and run, with the error naming the arm when one has
no decision. Estimated one lane of about 20 minutes of agent time.

**D____ (B): an opaque predicate gets a derived decision only where its
body is visible (`unfolding`)? [rec: yes]**
The alternative is to derive one everywhere, which lets `byComputing`
through the decision learn what `opaque` hides. With "yes", the way to
make an opaque predicate a test everywhere stays a hand-written instance.

**D____ (C): recursive predicates (`allPositive xs`), as a later stage?
[rec: yes, after stage 2, with its own short note first]**
The problem: the predicates people most often name are recursive over a
list or tree, and A alone refuses them (cleanly). The change: the decision
helper is itself recursive, calling itself where the predicate does, and
goes through the ordinary termination check. It needs a note because a
recursive helper of a *using* declaration is new to lifting, and because
at that point sharing one decision per predicate (stage 4) may be the
better home for it. "No" leaves the hand-written instance for these.

## 9. Staged plan

Estimates are agent time, set from SW-6921 (the route this extends, Opus:
51 min in two rounds against 45 estimated) and the repo's median of about
0.3 of estimate.

| Stage | Work | Model | Estimate |
|---|---|---|---|
| 1 | SW-6966. `decide_match` takes the tree from an early-admitted `match` of the owner (`Preadmitted::matches`) as well as from a draft: kernel body instantiated at the call, variable arguments identified, others as `Draft::extra`; `decide_tree` unchanged. `examples/reject/let-match-bool-test-after-retry.sw` stays (its arm really has no decision) and gains the arm note; new accept example: appendix `RetryC` with `byComputing` checks, and one with a failure *between* the `let` and the use. The fix's test is `RetryC`, shown refused before. Hash snapshot for the new example. | Opus (core elaboration, D2506) | 15 min |
| 2 | SW-6964, if A is yes. The rule for any visible admitted definition and for drafted local definitions, together; the recursion test that refuses a recursive predicate at once; opaque per B. Each accept example in two forms (plain, retry forced). The cache test of §6. A counter of derivations per check (`STITCHWORT_RETRY_METRICS`-style) for stage 4's question. Guide (`docs/guide/10-proofs.md`, where SW-6921's paragraph is) and `docs/syntax.md`. The self-hosted formatter is not touched (no syntax). | Opus | 20 min |
| 2r | Review of stages 1 and 2: generated kernel terms (D2364), and the pairing of §5. | Opus | 10 min |
| 3 | One route: a draft's leaves decided at the use as well, so both states run the same code. Re-record the hash snapshots of the arm-by-arm examples; Overmind's rolling check covers AoC. | Opus | 15 min |
| 4 | Only if stage 2's counter shows a predicate derived many times in std, AoC or the roguelike: share one decision per definition when it used nothing from the use's context. No change to what is accepted. | Sonnet after a short note | 20 min |
| C | If C is yes: note, then the recursive helper. | Fable note, Opus build | 15 + 25 min |

Stage 1 doesn't wait for any decision.

## Appendix: the probes

Run from a folder with `stitchwort.yaml` (`sources: [.]`), one file per
namespace, each `check --no-cache NAME` with
`STITCHWORT_RETRY_METRICS=trace`, release binary of `9d7550d031`.

**`NoRetryC`: accepted** ("checked 1 namespace", no retry fired).

```
namespace NoRetryC

import Std (List, Nat, Option)

def pick (xs: List (Option Nat)) (weight: Option Nat -> Nat): Option (Option Nat) :=
  let big := match
    | Some n => n > 5
    | None => 1 = 2
  let found := xs.find big
  match picked: xs.minBy weight with
    | None => found
    | Some chosen => found
```

**`RetryC`: refused.** The same, with `weight` reached through a local
definition:

```
  let found := xs.find big
  def choices (x: Option Nat): Nat := weight x + 1
  match picked: xs.minBy choices with
```

```
retry local_retries: fired at probe/RetryC.sw:10:7 after E-LOCAL-DEFINITION: the local definition `choices` can't be used here
  retry pure_first: fired at probe/RetryC.sw:9:16 after E-TYPE-MISMATCH: `big` can't be used as a `Bool` test
  …
retry local_retries: failed again E-TYPE-MISMATCH
[E-TYPE-MISMATCH] Error: `big` can't be used as a `Bool` test
 9 │   let found := xs.find big
   │ a function returning `Bool` is expected, and this has type `Option _ → Prop`: nothing decides its proposition
   │ Note 3: annotate `big` with a `Bool` result, `let big: Option Nat → Bool := …`: …
```

**`RetryB`: accepted.** `RetryC`'s shape with pairs (`let less := match |
(a, b) => a < b`, `xs.find less`): `local_retries` fires twice and the
second rescues.

**`Clauses`: refused** (SW-6964), "`Shape.big` can't be used as a `Bool`
test … nothing decides its proposition":

```
type Shape = | Circle (r: Nat) | Rect (w: Nat) (h: Nat) | Dot

def Shape.big: Shape → Prop
  | Circle r => r > 5
  | Rect w h => w > 5 ∧ h > 5
  | Dot => 1 = 2

def bigs (xs: List Shape): List Shape := xs.filter Shape.big
```

**`IfUse`: refused**, `def size (s: Shape): Nat := if s.big then 1 else
0` gives `E-AUTO-NONE` "no way to decide `s.big`"; `if (Circle r).big then
…` is accepted, since it computes.

**`TopMatchB`, `LocalDef`, `OpaqueUse`: refused** with the same message:
`def big (o: Option Nat): Prop := match o with …`; a local `def big:
Option Nat → Prop` with arms used by `xs.filter big` in the same body; and
`opaque def big`.

**`ByHand`: accepted**, and `bigs [Some 9, None, Some 2] = [Some 9]` by
`byComputing`:

```
instance bigDecide (o: Option Nat): Decidable (big o) :=
  match o with
    | Some n => Nat.decLessThan 5 n
    | None => Nat.decEq 1 2
```

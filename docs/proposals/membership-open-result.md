# SW-5805: `x ∈ s` where the expected type is still open

Paper lane, Fable, 3 Dec 2026. Probes run with main's release binary
(`29df81949`) on a scratch project; nothing in the repo was changed.

## In plain words

**The problem.** `x ∈ s` has two readings: a test (`s.contains x`, a `Bool`)
and a proposition (`s.contains x = True`). It picks the test only when a
`Bool` is expected at the moment it is checked. In a call such as

```
cost c (_ => y ∈ s) (_ => False) …
```

the two thunks share a result type `a` that nothing has fixed yet when the
first thunk is checked. So `∈` picks the proposition, `a` becomes `Prop`, and
the second thunk's `False` is quietly turned into the proposition
`False = True`. Swap the two thunks and you get the test instead. Nothing is
reported either way.

**The change (recommended).** When `∈` is checked against a type that is
still unknown, it waits, as a dot call on an unknown receiver already does,
until the end of the enclosing call. If something else there says the type
(the sibling `False` says `Bool`), `∈` takes the matching reading. If nothing
says, it is the proposition, as today. The same for `⊆` and the comparisons
(`≤`, `<`, `=`, …), which behave identically today.

**What it should do.** `(_ => y ∈ s) (_ => False)` and
`(_ => False) (_ => y ∈ s)` mean the same thing, both `Bool`. Day 3's
`[a := Bool]` workaround becomes unnecessary. Programs where nothing else
fixes the type keep their meaning and hashes. (Estimated, not measured: few
declarations change; stage 1 measures it.)

## 1. Reproduction

Probe project: `…/scratchpad/sw-5805/p` (`Probe.Main`, `Probe.More`,
`Probe.Day`). With

```
def size [a: Type] (c: Bool) (yes: () -> a) (no: () -> a): Nat := …
def pick [a: Type] (c: Bool) (yes: () -> a) (no: () -> a): a := …
```

`stitchwort dev term` prints these elaborated bodies (all check without any
diagnostic unless noted):

| Source | Elaborated | `a` |
|---|---|---|
| `size c (_ => s.contains y) (_ => False)` | unchanged | `Bool` |
| `size c (_ => y ∈ s) (_ => False)` | `size c (_ => y ∈ s) (_ => False = True)` | `Prop` |
| `size c (_ => False) (_ => y ∈ s)` | `size c (_ => False) (_ => s.contains y)` | `Bool` |
| `pick c (_ => y ∈ s) (_ => False)`, result annotated `Bool` | `pick c (_ => s.contains y) (_ => False)` | `Bool` |
| `let r := pick c (_ => y ∈ s) (_ => False); r` at `Bool` | **`E-AUTO-NONE`**: no way to decide `if c then … else False = True` | `Prop` |
| `size c (_ => y ∈ xs) (_ => False)` (a list) | `… (_ => y ∈ xs) (_ => False = True)` | `Prop` |
| `size c (_ => x ≤ y) (_ => False)` | `… (_ => x ≤ y) (_ => False = True)` | `Prop` |
| `size c (_ => False) (_ => x ≤ y)` | `… (_ => False) (_ => x <= y)` (the test) | `Bool` |
| `size c (_ => s ⊆ t) (_ => False)` | `… (_ => s ⊆ t) (_ => False = True)` | `Prop` |
| `size c (_ => x = y) (_ => False)` | `… (_ => x = y) (_ => False = True)` | `Prop` |
| `size c (_ => x == y) (_ => False)` | `… (_ => (x.decEq y).holds) (_ => False)` | `Bool` |
| `size c (_ => y ∉ s) (_ => False)` | `… (_ => (s.contains y).not) (_ => False)` | `Bool` |
| `size c (_ => y ∈ s && c) (_ => False)` | `… (_ => s.contains y && c) (_ => False)` | `Bool` |
| `count [y ∈ s, False]` | `count [y ∈ s, False = True]` | `Prop` |
| `count [False, y ∈ s]` | `count [False, s.contains y]` | `Bool` |
| `one (if c then y ∈ s else False)` | `one (if c then y ∈ s else False = True)` | `Prop` |
| `one (y ∈ s)`, `ys.map (y => y ∈ s)` | the proposition | `Prop` |

Three things the table shows:

- It is **order-dependent**: the first sibling to be checked decides for all.
- It is **not special to `∈`**: `≤`, `=` and `⊆` do the same. Any fix for `∈`
  alone leaves the same trap one operator over.
- `∉`, `&&`, `||` already go the other way: with nothing known they try the
  `Bool` reading first (`logic.rs`'s module doc). So today `y ∈ s` in an open
  thunk is a proposition and `y ∉ s` in the same place is a `Bool`.

**The day 3 shape** (`Probe.Day`): the statement

```
Bool.ifThenElse.time (x ∈ s) (_ => y ∈ s) (_ => False) (_ => 5) (_ => 0) ≤ 6
```

elaborates with `(_ => y ∈ s) (_ => False = True)` at `a := Prop`, and is
accepted. It is even accepted as a proof of the `[a := Bool]` statement,
because the time function unfolds to a `match` that mentions neither thunk.
So here the wrong reading is silent and harmless; in day 3 it surfaced as an
`arithmetic` failure against `Forest.completesSquare.time`, whose own call is
at `Bool`. In `viaLet` above it is a confusing `E-AUTO-NONE` far from the `∈`.

## 2. How `∈` chooses today

`crates/elab/src/membership.rs`, called from `check.rs:3158` (infer) and
`check.rs:7639` (check):

- `infer_member` (nothing expected): always the proposition. `List.Mem x c`
  on a list, `c.contains x = True` on a set, map or bag.
- `check_member` (against `expected`): `is_bool(expected)` forces the
  expected type once. If it is `Bool` now, the test (`c.contains x`; a
  written range's two comparisons; a list's `List.Mem` decided by
  `List.decMem`). Otherwise the proposition is checked against `expected`;
  when `expected` is an unsolved unknown, that check solves it to `Prop`.
  That is the commitment.
- `container_kind` infers the container, reads its type's head and undoes the
  inference. An unknown container type is taken to be a list. This is the
  other "decides on the spot" (SW-5779's real bug: a set whose type arrived
  late got `List.Mem`).

A dot call differs in two ways. `s.contains y` always has type `Bool`, so it
*tells* the open type rather than asking it. And where its receiver's type
is unknown it is queued (K2 in `queue.rs`) and resumed at the end of the
enclosing application (resume point W1).

The postponement queue (`crates/elab/src/queue.rs`,
`docs/proposals/postponement.md`) already has what option A needs: items
blocked on an unknown, placeholders, resume points W1 to W4, and defaults by
priority at the end of a declaration part (`Priority::FieldNames`,
`Priority::Nat`).

## 3. Options

### A. `∈` waits while the expected type is unknown (recommended)

A new queue item, say `Reading`: created in `check_member` when the forced
expected type is an unsolved unknown; blocker, that unknown; placeholder of
the expected type. Resumed (W1 and the rest) once the unknown is solved, by
running `check_member` as it is today. Default, at a new lowest priority
after `Nat`: the proposition, which solves the unknown to `Prop`. The same
item serves `⊆` (`subset.rs`) and the comparisons.

`infer_member` is untouched: with nothing expected, and in type positions,
`∈` is the proposition at once.

### B. A warning when a `Bool` is coerced because `∈` fixed the type

Keep the rule; warn where an open type was solved to `Prop` by a
two-reading operator and a `Bool` sibling was then turned into `b = True`
("`y ∈ s` is a proposition here, since nothing asked for a `Bool`, so
`False` became `False = True`: annotate `(y ∈ s: Bool)`"). Narrow and almost
free of false positives, but the user still has to annotate, the order
dependence stays, and the list-literal and `if`-branch rows need their own
detection.

### C. `∈` defaults to `Bool` in a computational position

There is no such position to test for: day 3's thunks sit in a theorem
statement, and they wanted `Bool`. The workable form of C is "A with default
`Bool`": against an unknown that nothing else settles, the test. See D3940.

### D. Leave and document

The trap is silent, order-dependent and already cost a session; the error
note that exists ("…it is a `Prop`, since nothing asked for a `Bool`") only
fires in the `E-AUTO-NONE` case.

## 4. Judged by the end state

| | A (wait, default `Prop`) | A with default `Bool` | B (warn) | D |
|---|---|---|---|---|
| Sibling order matters | no | no | yes | yes |
| Determinism | queue order is fixed (resume points, priorities); same input, same term | same | unchanged | unchanged |
| Hashes | change only where something else later fixes the open type | also wherever nothing fixes it (`one (y ∈ s)`, `ys.map (y => y ∈ s)`) | none | none |
| One rule to teach | "a proposition unless a `Bool` is asked for", now regardless of order | two: infer gives `Prop`, an open check gives `Bool` | today's, plus a warning | today's |

**Programs that change meaning under A.** Exactly those where a two-reading
operator is checked against an unknown that is later solved to something
other than `Prop`. Today those are the `False = True` rows above (sibling
`Bool` coerced), plus propositions later decided into a `Bool`. In every such
case the new term is the `Bool` test, and the old one was either wrong for
what was written or equal in value after deciding. A sibling of another type
(`(_ => y ∈ s) (_ => 3)`) is an error both ways; after A it points at the
`∈` ("expected `Nat`") rather than at the `3` ("expected `Prop`").

**`if h: x ∈ s`.** Unaffected: `if` reads its condition itself, never
against an unknown (probe `ifH` unchanged in kind).

**`∀ (x ∈ s) => P`, `∃ (x ∈ s)`.** Unaffected: the lowering puts `x ∈ s` in
a type position, which goes through `infer_member` (probe `bounded`).

**Decidability.** Resumed at `Bool`, `∈` does what it does today at `Bool`:
`contains` on a set, map or bag, `List.decMem` on a list. The queue already
has a `Decide` item (D2035) for a decision that holds a placeholder, so a
proposition containing a waiting `∈` that is itself decided is covered in
kind; stage 1 tests it.

**`let`.** `let r := y ∈ s` infers, so it stays a proposition. A `let` whose
value is a call with open thunks is settled at that call's W1.

**L-MEMBERSHIP.** SW-5779's narrowing (no hint where the container's or the
expected type is open) stays under A. `s.contains y` *makes* the open type
`Bool`; `y ∈ s` under A only *accepts* `Bool` if someone else says it. In
`size c (_ => s.contains y) (_ => x ≤ y)` the rewrite to `∈` would still
change the term (both wait, both default to `Prop`). Only default `Bool`
would let the hint fire there again, and only for the expected-type half;
the container half needs the separate change in the findings.

**Risks for stage 1 to check.** The effects pass has its own
"proposition against a `Bool` parameter" rule (`effects.rs:4576`, `4868`)
that reads the parameter type early; an operand of `∈` that performs an
ability in an open thunk needs a test. And `container_kind` runs at resume,
later than today, so a container whose type was unknown at the first visit
may now be known: a change for the better, but a hash change.

## 5. Recommendation

Option A with default `Prop`, for `∈`, `⊆` and the comparisons together.
It removes the order dependence and the silent `False = True`, keeps the
one-line rule, and leaves every program where nothing else speaks as it is.
B is the fallback if A is declined.

## 6. Decisions for Matt

**D3939: should `∈`, `⊆` and the comparisons wait for an expected type that
is still unknown, taking the `Bool` reading if a sibling says `Bool`?
[rec: yes]**

- The problem: `f (_ => y ∈ s) (_ => False)` silently makes both thunks
  propositions (`False = True`); the swapped order makes both `Bool`.
- The change: the operator waits until the end of the enclosing call, as a
  dot call on an unknown receiver does.
- What it should do: both orders give `Bool`; day 3's `[a := Bool]` is no
  longer needed. Few declarations change hash (estimated; stage 1 measures).
- Doing `∈` alone would leave `≤` and `=` with the same trap, so the
  recommendation is all of them under one rule.

**D3940: when nothing else says the type, does a waiting `∈` end as the
proposition (today's result) or the `Bool` test? [rec: the proposition]**

- For the proposition: one rule ("a proposition unless a `Bool` is asked
  for"), the same answer as `let r := y ∈ s`, and no meaning changes beyond
  D3939's.
- For `Bool`: `ys.map (y => y ∈ s)` would be a `List Bool`, which is likely
  what a program wants; `∉`, `&&` and `||` already default that way; and
  L-MEMBERSHIP could offer `∈` in open-result places again. Against it: two
  rules, since `let r := y ∈ s` and type positions must stay propositions.
- Only needed if D3939 is yes; it can be revisited later without redoing
  stage 1 (it is one priority's default).

## 7. Stages

| Stage | What | Model | Estimate |
|---|---|---|---|
| 1 | `Reading` item for `∈` and `⊆`: queue when expected is an unsolved unknown, resume through `check_member`/`check_subset`, default `Prop`. Accept examples from the table in section 1 (both orders, list literal, `if` branches, `let`, a decided one, an effectful operand), each with its elaborated term pinned. Re-record prelude, examples and projects hashes; report every declaration whose hash moved | Opus (elaborator core, D2506) | 40 min |
| 1v | Verifier: hash snapshots, accepted and rejected examples; Overmind's rolling check covers AoC and the roguelike. The orchestrator reads the moved declarations: each should go from a `… = True` shape to the test | orchestrator | 5 min |
| 2 | The comparisons (`≤ < ≥ >`, `=`, `≠`) through the same item; same examples with `≤` | Opus | 30 min |
| 3 | Docs: `docs/syntax.md` (membership, comparisons, the L-MEMBERSHIP row's reason), the guide's page on tests and propositions, the wording of the "nothing asked for a `Bool`" notes; drop `[a := Bool]` in day 3's `Cost.sw` and check that day | Sonnet | 20 min |
| Fallback | Option B's warning, if D3939 is no | Sonnet | 30 min |

No kernel change; the self-hosted formatter is unaffected (no syntax).

## 8. Findings

- **`∉` and `∈` disagree in an open position.** `size c (_ => y ∉ s) (_ => False)`
  is `Bool` today (`!` tries `Bool` first), `y ∈ s` there is `Prop`. D3940
  decides whether that matters; worth a line in `docs/syntax.md` either way.
- **The container's type is the other half.** `container_kind` takes an
  unknown container type to be a list on the spot. Waiting there too (blocker:
  the container type's head, default list) is the same mechanism and would
  close SW-5779's original bug class at the source, then let L-MEMBERSHIP
  drop the container half of its narrowing. A follow-up ticket after stage 1.
- **A statement about `Bool.ifThenElse.time` at the wrong `a` is accepted
  and proves the right one** (`Probe.Day`): sound, since the time function
  ignores the thunks, but it means a wrong reading in a cost statement can
  go unseen. D3939 removes the common cause.
- **List literals and `if` branches have the same first-one-decides
  behaviour** (`[y ∈ s, False]` vs `[False, y ∈ s]`). Stage 1 covers them if
  elements and branches are checked against the shared unknown before any
  default runs; the examples pin it.
- Not checked: `size c (_ => y ∈ s) (_ => c)` with `c: Bool` printed its
  second thunk as `(_ => c)` under `a := Prop`. Either the printer hides a
  `c = True` coercion or something else happens; a two-minute look for
  stage 1.

## Working friction

- A `def` needs a result type, so "the result type is open" had to be built
  with a helper whose `a` appears only in thunks, or a `let`. About 2 min. A
  line in the brief ("reproduce with a helper `[a: Type] … (() -> a) …: Nat`")
  or a repro file on the ticket would have saved it, as SW-5779's lane also
  said.
- Importing a std theorem by its file: I tried three `import Std.Bool.Time …`
  spellings before finding that `Bool.ifThenElseTimeAtMost` needs only
  `import Std (Bool)`. About 2 min. The crib in `docs/syntax.md` could say
  that a std file's path is not a namespace and that a theorem is reached
  through its type's import.
- `stitchwort dev term` was the right tool for "what did each sibling
  become" and isn't in the lane instructions' list of where things are; I
  found it through `dev --help`. Under a minute, but worth a line in the crib.

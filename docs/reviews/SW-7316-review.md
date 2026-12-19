# SW-7316 review: a match used as a test, decided after a retry too

Reviewed: `lane/SW-7316`, commit `baeb9adf2d`, against `main` at
`ef6d251a8f`. Reviewer: Fable (paper lane: read, probe, no code changes),
19 Dec 2026.

## Verdict: merge

No narrowing found, no soundness question, and the retry routes give the
same decision helper as the plain route in every probe but one kind
(finding 1, not blocking). Four follow-ups are listed at the end; none
needs to land first.

What was and wasn't established:

- **Measured** (both binaries on the same files): 4 probe files, 50
  definitions. `main` accepts 20 and the lane accepts all of those; the
  lane accepts 18 more (all retry variants `main` refuses); the errors
  for the 12 both refuse are identical.
- **Measured**: the hash snapshots of the 32 existing examples whose names
  contain `let-match`, `decid`, `early`, `retry` or `local` are unchanged
  on the lane.
- **Argued from the code, no counterexample constructed**: that an
  early-admitted decision can't make a `main`-accepted file fail (question
  1), and the reverse residue of question 2.
- **Not measured**: `main`'s hashes for the probes (the CLI prints no
  hashes and I didn't add files to the main checkout), so "the lane
  doesn't change the terms of a retry program `main` already accepts" is
  not shown; see finding 3.

## 1. Narrowing (D3688)

Nothing accepted on `main` was refused in any probe, and I found no route
in the code by which it could be.

**What part 1 changes in `preadmit`.** A decision draft now has its
`match`'s `in_body` (was `false`), so it is a candidate for early
admission. Three effects:

- It is admitted only with the `match` it decides: its goal holds that
  `match`'s metavariable, so `calls_out` drops it whenever the `match`
  isn't a candidate. The `match`'s own candidacy doesn't read the
  decision (nothing in the `match` refers to it).
- Drafts whose context has a `let` holding the decision (`let kept :=
  xs.filter big`, then anything after it) were never candidates on
  `main`, because the decision never was (`in_lets`: not a candidate and
  not pending). Now they are. This is the commit message's "kept every
  later local definition from being admitted". It only adds admissions.
- A decision whose `match` waits for the owner is now marked pending
  (was: neither), so later drafts under such a `let` are no longer held
  back by it. That is the rule the comment there states for a waiting
  `match`; again it only adds admissions.

So each round admits a superset of what `main` admits. For that to refuse
a `main`-accepted file, something admitted earlier would have to break a
later attempt. On `main`, a body with a retry and a decided `match` is
accepted only when the proposition isn't met as a call of the helper in
the last attempt: the helper wasn't admitted (it waits for the owner), or
the call computes (the use is under a split on what the `match` matches:
`orphanRetry`, `orphanBetween` below). Both shapes are in the probes and
pass on the lane.

**The one new failure route**, not constructed: `preadmit`'s batch goes to
`resolve_batch`, and a non-fatal error there ends the declaration with
the first attempt's error (`lib.rs`, the `Err(_) =>` arm). A decision the
kernel refuses is now in that batch. On `main` the same body is refused
too (the next attempt meets the helper's call and nothing decides it),
unless the call computes in the next attempt *and* the drafted decision
is one the kernel refuses. `decide_tree` builds each leaf at the branch's
goal and SW-6921's review covered that, so I don't believe this is
reachable; it is the place to look if a report ever comes in.

**`Head::Def` in `decide_match`.** On `main` a proposition headed by a
definition fell through to `E-AUTO-NONE`. Now it reaches
`decide_admitted`, which returns `None` for any definition that isn't in
`Preadmitted::matches`, so every other definition behaves as before. For
the owner's own helpers an undecided leaf is still an error, as before
(the three `undec…` probes give the same `E-TYPE-MISMATCH` text on both
binaries, plain, retry after, retry before).

**Wrong captures and shadowing.** `admitted_decision` fills a capture the
proposition doesn't settle from the variable at the *same level* with the
same name and a convertible type. This is not a soundness question:

- The call is `D′ args` with `D′ : (caps) → Decidable (D caps)` a
  kernel-checked definition; the arguments are solved by unifying that
  type with `Decidable prop`, and any filled by hand are checked to have
  the parameter's type. Whatever is picked, the term has type `Decidable
  prop` and the owner's body goes through the kernel as usual. A wrong
  pick can at worst be refused, never lie.
- A pick can't even be "another variable of the same name": a decision
  drafted from a draft has the `match`'s context, and every use of the
  `let` extends that context, so the same level is the same variable.
  `shadowRetry`/`shadowBetween` (a `let eq := 3` shadowing the instance's
  name between the `match` and the use) are accepted and give the plain
  route's helper hash.
- If the variable was replaced by a case split or is out of scope, the
  reuse is declined and the call is decided from the case tree instead.

## 2. Determinism

Each row is one definition in three forms: plain, a retry forced after
the use (`match lightest: kept.minBy weight`), and one forced between the
`let` and the use. "yes/no" is accepted or refused.

| Case | main plain / after / between | lane plain / after / between |
|---|---|---|
| inline clause lambda as the test | yes / yes / yes | yes / yes / yes |
| one `match`, two uses, different lists | yes / no / no | yes / yes / yes |
| two `match`es, two uses | yes / no / no | yes / yes / yes |
| `match` and use under a lambda | yes / no / – | yes / yes / – |
| `match` outside, use under a lambda | yes / no / no | yes / yes / yes |
| use inside a local definition | yes / yes / – | yes / yes / – |
| use under a split on a captured variable | yes / yes / yes | yes / yes / yes |
| the same with a hypothesis about it (`orphan…`) | yes / yes / yes | yes / yes / yes |
| literal comparison, literal equation, captured limit | yes / no / no | yes / yes / yes |
| instance in scope, its name shadowed by a `let` | yes / no / no | yes / yes / yes |
| mixed: `Bool` match and `Prop` match, used twice | – / no / – | – / yes / – |
| an arm nothing decides | no / no / no | no / no / no (same text) |
| instance only in a local definition at the use | no / – / no | no / – / no (same text) |

On the lane no row depends on the retry. The last row is the proposal's
§5 residue in the other direction (the retry route decides leaves in the
use's context, the draft route in the `match`'s): a local definition with
its own `[auto eq: DecEq a]` is refused on every path, so it doesn't show
there. A lambda's parameter isn't an instance, so I couldn't bind one
between the `let` and the use any other way. The residue stays as the
proposal states it: open in principle, no case known.

## 3. Generated terms

**Types.** Both new routes build the goal as `Decidable (owner.%matchM
params)`: `decide_admitted` writes `Term::Data(decidable, [own_call])`
with `own_call` the helper applied to the draft's variables, and the
reuse route unifies the stored helper's result type with `Decidable prop`
and returns `None` on any mismatch. The kernel checks the helper's
definition against that type when it is lifted or admitted.

**Hashes across routes** (lane, hash snapshot of a temporary example;
first 8 hex digits; the decision helper is the second of each pair):

| `match` | plain | retry after (reuse) | retry between (case tree) |
|---|---|---|---|
| `n > limit` / `0 = 0` | `3671ee31`, `cd05ff9a` | same, same | same, same |
| `k < n` / `0 = 1`, captured `o`, hypothesis | `6d2606a8`, `cc301538` | same, same | same, same |
| `y = x` / `1 = 2`, `DecEq a`, name shadowed | `04a8c0a4`, `982be318` | same, same | same, same |
| `n > 5` / `0 = 0` | `3aecf482`, `90ae5ce7` | same, same | same, **`8aef6934`** |
| `n < n + 1` / `1 = 2` | `c28c39ed`, `ca7e6b33` | same, same | same, **`8409486a`** |

The lane's own snapshot shows the same split: `wide`, `letArm`,
`dependent` and `keep` have one decision hash on all three routes;
`bigOptionsBetween` and `sizeBetween` (`n > 5`) have `f559ca93` where the
other two routes have `269649a7`.

So the reuse route gives exactly the plain helper (it *is* the helper the
first attempt drafted), and the case-tree route gives the same helper
except when a leaf has a number literal (finding 1).

**Helpers nothing calls.** I looked for a decision admitted early and then
left uncalled. In `orphanRetry` the first attempt drafts the decision,
and in the next the proposition computes under the split, so nothing asks
for a decision there. But the enclosing `match` was admitted early in the
same batch with its call of the decision, and the next attempt reuses
that `match` (`orphanRetry.%match2` has the plain route's hash
`80c5c4e0`), so the decision is called after all. I found no case of a
truly uncalled early decision; one would be a kernel-checked definition
that shows only as an extra `owner.%matchN` in the hash list and a shift
in the numbers after it. Errors and search don't name these helpers.

## 4. Tests run

In the worktree, release build of the commit:

- The brief's filter (`test(/examples::(accept|reject)::.*(match|decid|let|local)/)`)
  selects nothing: the example sweeps are a few big tests, picked with
  `EXAMPLES`/`NAME` (`docs/testing.md`, "One example, not a name filter").
  `match` alone names 275 files, so I narrowed it.
- `task test:example NAME='let-match,decid,early,retry,local'`: 7 sweeps
  run, 7 passed (accept, reject, soundness, goals; files and projects).
  This includes `reject/let-match-bool-test-after-retry.sw`, which still
  fails with `E-TYPE-MISMATCH`.
- `hash_stability::examples` with the same `EXAMPLES`: passed (32
  snapshots, the new one included, compared without recording).
- `task snap:hashes NAME=zz-sw7316-probe` on a temporary example (removed
  again with its snapshot; the worktree is clean apart from this file).

## Findings and follow-ups

1. **A literal in a leaf gives a different decision helper on the
   between route** (`n > 5`, `n < n + 1`; not `n > limit`, `k < n`,
   `y = x`). Both helpers have the type `Decidable (owner.%match1 o)` and
   pass the kernel, so results agree; the terms differ. I didn't see the
   terms (no CLI prints them). The likely cause is that the leaf read
   from the kernel body is no longer the leaf as written, and the
   decision search picks by the written form (`decision_as_written`,
   `auto.rs`). It matters if a proof ever looks at the decision term, or
   if one of the two computes slower. The proposal's §5 expects the
   *owner's* term to differ between states, not the helper's content.
   Follow-up ticket: print both helpers and make the case-tree route
   decide the leaf the draft route decides.
2. **A gap in helper numbers**: `twoRetry` (two uses, retry after) has
   `%match1`, `%match2`, `%match4` and no `%match3`. A number is taken by
   something that doesn't become a definition, probably the second use's
   decision merging with the first. Harmless, but a later edit that
   removes the gap renumbers. Small ticket.
3. **Terms of retry programs `main` already accepts** (`orphanRetry`,
   `orphanBetween`: the use under a split, where the call computes). From
   the code, `main`'s last attempt decides the computed proposition
   directly, and the lane reuses the early-admitted `match` that calls
   the decision helper, so the lane's term is the plain route's rather
   than `main`'s. That is the better end state, and no existing snapshot
   moved, but I couldn't measure `main`'s side. The verifier's hash
   snapshots are the check.
4. **Part 1 is the proposal's option 3 on top of option 2.** §4 calls
   option 3 "not an end state: it leaves two routes". The lane needed it
   for the retry-after-use cases (a drafted decision left in a `let`
   kept later local definitions out of early admission), and where
   measured the two routes agree. Stage 3 of the proposal (leaves decided
   in the use's context on every route) is where they should become one;
   worth a line on that ticket.
5. **A stale comment**: `examples/reject/let-match-bool-test-after-retry.sw`
   says the early-admitted helper "isn't decided arm by arm". It is now;
   the file still fails for the expected reason because the arm has no
   decision.

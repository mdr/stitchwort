# Review: SW-5213 stage 1, one helper per content (lane/SW-5213, 6034101e1)

Reviewer: Opus paper lane, 30 Nov 2026. Read only: no builds, no tests, no probes run.
Scope: `git diff main...lane/SW-5213`, mainly crates/elab/src/{lift,local,lib,decreasing,partial}.rs,
against docs/proposals/clause-lambdas-in-proofs.md (option A).

## Verdict: merge with fixes

The core reuse rule is sound and keeps meaning. A call of helper `h args` stands for the same
function as a new helper would whenever `h`'s stored type and body are `same_term` with the
draft's (`Var`/`Def` by identity, `Sort` levels exactly, `Pi`/`Lam`/`App` icity exactly, proof
marks agreeing, `Case`/`NumCase` structure exactly). Things that could make two helpers alike only
up to something that matters are all checked or excluded:
- Implicit arguments and solved unknowns end up as terms in the type and body, so they are compared.
- Capture order and types are the leading `Pi`s of the type, compared position by position. The
  call's `args` follow the draft's own `ordered`, which is the order of those `Pi`s.
- Universe levels are in `Sort`.
- An open ability row is an unsolved meta. `zonk_keeping(.., |_| false)` refuses it, so it never
  matches.
- Opaque and `unfolding` helpers are excluded.
- Only `State::Final` helpers are candidates, so no helper is reused before it is final.

I found no way to make a statement silently mean something else. The findings are about one
regressed diagnostic, the retry path accepting differently, error-path robustness, one tool
(`stitchwort uses`) and docs that promise more than stage 1 does. Fixes 1 to 3 are small and
should go in before the merge. The rest can be tickets.

## Findings

### 1. W-MATCH-NOT-FOUND from a preadmitted part is now lost (medium; regression)
`crates/elab/src/lib.rs:3572-3580`. At the start of each retry, every `W-MATCH-NOT-FOUND` the
previous attempt pushed is dropped, on the reasoning that the next attempt "warns again if not".
That holds only for code the next attempt elaborates again. A local `def` or a body `match`
admitted by `preadmit` is *not* elaborated again (the comment two lines down says so for the
other warnings). So a `match c: e` inside it that really misses its expression loses its warning
for good.

Failing scenario: a definition whose local `def go` contains `match c: e with …` where `e` isn't in
the goal (attempt 1 warns), and whose body fails on attempt 1 in a way that admitting `go` early
fixes (SW-5107's case: the body's theorem about `go` needs `go` final). Attempt 2 succeeds, `go`
isn't elaborated again, and the warning is gone. On main it is kept.

Fix: drop only the warnings whose span isn't inside something just preadmitted (the
`preadmitted.locals` keys' `whole` spans and `preadmitted.matches` spans). Or drop only the
warnings whose span is in the owner's top-level body outside every preadmitted draft. Test: an
example with that shape asserting the warning.

### 2. `reuse_helper` can replace E-MUTUAL-SIGNATURE, or any recoverable lift error, with a raw zonk error (low-medium; error path)
`crates/elab/src/lift.rs:1412` (and 1424 for the body). `self.parts(d, ordered, &|_| false, false)?`
zonks while keeping no unknown. `zonk_keeping` *fails* on any unsolved meta (lib.rs:1978-1992),
and the `?` aborts the whole `resolve_batch`. The normal path first calls `parts` keeping the
batch's frozen metas (`&in_batch`), which is how it reaches its E-MUTUAL-SIGNATURE message for a
singleton draft whose type still holds its own frozen meta. With reuse in front, that case (and
any other draft whose type still holds a batch meta) errors in zonk first, with a worse message.
This applies only when `made` or `reusable` is non-empty. In practice that is almost always: any
declaration that mentions a std definition with a lifted `match` has candidates.

Fix: in `reuse_helper`, compute `parts` with `&in_batch` (pass it in), and return `Ok(None)` if
`ty` or `args` still mentions a meta. Or map a non-fatal `Err` to `Ok(None)`. Reuse should never be
able to fail a batch the normal path would handle.

### 3. Which candidate is picked depends on term order, and the search compares by id (medium; robustness and determinism of outcome)
`crates/elab/src/lift.rs:1415-1428, 1438-1475`. Candidates are `made`, then `reusable` in roots
order: first the defs met in `seen` (the body), then the owner's type, then the drafts. The first
one with the same type and body wins. This is deterministic for a given file, and hashes don't
care, since names aren't hashed. But it isn't *the helper the user means*. Say a theorem refers to
two program definitions `f` and `g` that each contain the same lambda: two distinct helpers, since
`f` doesn't refer to `g`. If `g` appears in the body before `f`, the proof's copy becomes
`g.%match1`, while the hypothesis `found: f xs = …` unfolds to `f.%match1`. Then
`match c: xs.find (match | …)` still misses (`matching::same_in` compares `Def`s by id), even
though the copy is "alike in every arm". Reordering the proof's text changes the outcome.

Fix (cheap, for stage 1): when several match, pick a canonical one, the lowest `DefId`. That makes
the choice independent of term order, though it is still not guaranteed to be the one in the
hypothesis. Lasting fix (stage 3, or now): in the occurrence search only, treat two helper `Def`s
with `same_term` type and body as the same. This is an elaborator-only comparison, no kernel rule,
and the note's option B without its kernel half. File it at least.

### 4. Retry path: rows settled early can turn a previously accepted program into a mismatch (low; accepts fewer programs, narrow)
`crates/elab/src/local.rs:499-507` and `crates/elab/src/lift.rs:346-366`.

**Rows settled early.** `preadmit` now runs `settle_rows(None)` on a *failed* attempt. That
defaults to ∅ every row left open at the failure point, so drafts closed only by that defaulting
are admitted with ∅ rows. The comment says the end of the body would set them the same way. That
is true only if nothing after the failure point would have solved them otherwise.

**Commitment in `admitted_match`.** It now commits to the preadmitted helper whenever
`conv_now(ty, goal)` fails and the goal has *any* unsolved unknown (`has_unsolved`, which isn't
limited to rows). The comparison is deferred to `compare_awaiting_helpers` at the end. On main the
same case returned `None` and drafted the `match` afresh, which could still succeed.

**Failing shape** (not probed): a body that needs a retry, with a lambda whose row is open at
attempt 1's failure point and is solved to a non-empty row by code after that point. Attempt 2 then
fails at the end with a row mismatch, where main accepted it.

Fix: in `admitted_match`, defer only when every unsolved unknown in the goal is a row unknown
(`attempt.row_metas`), and keep `None` (draft afresh) otherwise. Accept the narrow row case, or
probe it. Also worth a probe: `noBigMeansNone`-style retry plus `let p := match | …` used later
through an effectful higher-order function.

### 5. `stitchwort uses` misses a reused lambda's references (low-medium; tooling)
`crates/driver/src/uses.rs:28-30, 55-85`. `users_of` reads each declaration's *direct* mentions
(`assumption::mentions` is not transitive) and credits a helper's mentions to the helper's
owner by name prefix. A theorem `t` whose source writes `xs.find (match | p => isBig2 p)` used to
own `t.%match1`, which mentions `isBig2`, so `uses isBig2` listed `t`. Now `t` calls
`firstBig.%match1`, whose mention is credited to `firstBig`, and `t` disappears from
`uses isBig2` although its text names `isBig2`. The same applies to `unused_in` in principle,
though there the helper's mention still counts for *someone*.

Fix: when a declaration mentions a lifted helper owned by another declaration, follow that
helper's mentions (transitively through `%match` helpers) and credit them to the declaration as
well. File as a ticket if not done here.

### 6. Docs promise more than stage 1 delivers (low; user-visible wording, Matt's to approve)
`docs/syntax.md:2545, 2645`, and the reworded note in `lift.rs` around line 2401 ("The same
`match` written again, alike in every arm, is that function").
- The copy is reused only after a *failed first attempt*, via the retry. A proof whose
  `match c: …` copy doesn't make attempt 1 fail (say every arm type-checks unrefined) keeps its
  `W-MATCH-NOT-FOUND`, and the arms get the goal unchanged, against what the docs say. Stage 2
  (reuse at the draft) closes this.
- "Over variables of the same types" leaves out the condition the ticket itself found on day 3
  (`part2PairwiseComplete`): an unrelated `let` in scope before the copy makes it capture more, so
  its type differs and there is no reuse.
- Exclusions not mentioned: a definition with an `unfolding` clause, a theorem's *statement*
  helpers (see 8), a candidate not reachable from what the declaration names (see 3), and
  `cases`-generated matches.

Suggest adding "when …" qualifiers, or holding the user-facing claim until stage 2. The
compiler note in particular now tells the user that writing it again makes it the same function.
It is shown exactly when reuse *didn't* happen, so it should say why it may not have (captures,
context).

### 7. Steps of `decreasing` definitions: reused helper outside `helpers` (low; theoretical)
`crates/elab/src/decreasing.rs:1450`, consumed at 1104 and 2303/2423. `Gen.helpers` is the
DefId range lifted since `first_helper`. A step `match` that now reuses a helper from *outside*
that range (a definition the step's body refers to) is no longer in `st.helpers`. So `congruence`
(2423) treats its call as an ordinary function call needing a congruence lemma, where before it
returned `None` as one of the step's own helpers. This can reach `plain_view_or_not`'s fallback
warning (`f.unfold` over `f.%step`), and only for a step lambda identical to one in a definition it
calls, applied to something mentioning a recursive call. It is rare, and it changes a warning, not
acceptance.

Fix: pass `seen = None` and restrict to `made` for the step, or add the reused ids to `helpers`.
`helpers` would need collecting from `resolved`.

### 8. Theorem statement helpers are never reusable (enhancement, not a bug)
`lift.rs:1480-1510`. `is_reusable_match` excludes every helper whose owner is a theorem other than
the owner. That covers a theorem's *statement* helpers too, which are part of its interface and
not proof-private (D3736 is about proofs). So `t2` citing `t1`, whose statement has a
`(match …)`, can't write the same lambda and get `t1`'s helper. Consider allowing helpers of
the statement (signature batch) of a referenced theorem. File for later.

### 9. Cost of `reusable_helpers` is unbounded and uncharged (low; performance, unmeasured)
`lift.rs:1438-1475`. It runs once per batch for almost every declaration with a `match`.
- It collects `Def`s from the whole body term, the owner's type, and every draft's body, goal and
  `let` values.
- It then scans the *entire body* of every non-theorem root (`defs(&body)` is a tree walk over
  `subterms()`, with no sharing memo, so a heavily shared body costs its tree size).
- Then a linear `same_term` over all candidates for each draft.

A proof mentioning big generated definitions (parsers, tables) pays for walking their bodies, and
nothing is charged to the budget. The design note proposed a hash index ("one hash and one map
lookup"). The implementation diverged.

Suggest: find a root's helpers by key prefix (`def_keys_under("f.%match")`) instead of walking
its body. Drop the "walk into lifted matches beyond roots" step, or cache it per session, keyed by
`def_hash` of type and body. At minimum, have the verifier or Overmind compare timings on
`examples/reject/refl-note-huge-parser-unfolding.sw` and one large AoC proof file before and after.

### 10. Reuse path skips per-site tables (informational; no bug found)
`lift.rs:1187-1204`. A reused draft gets none of the following:
- a `tables.lifted` row, so message labels "this `match`" point at the *original* site,
  possibly in another file;
- `match_columns`, so it uses the original's;
- `note_def`, run bodies, or `check_settled_awaiting`.

I checked the consumers:
- `explain_lifted` and the "print alike" counting become correct, since one id prints as one.
- `decreasing/plain.rs` twin lookups only apply to step helpers.
- `equation_notes` derives lemma names from the helper's own name.
- `equations.rs:4385` and `walk/mod.rs:970` use the original's columns.

The columns are the same for the same body, *except* that `cases`/`literal_facts` drafts (`draft`,
lift.rs:248) record `columns: None`, while `matching.rs` drafts record them. A user `match` that
reuses a `cases`-made helper with an identical body loses `walk`/equations column support for that
call, and vice versa. Rare. Could require `d.columns.is_some() == has(match_columns[id])` as a
reuse condition.

Skipping `check_settled_awaiting` is safe. Its job (SW-4910) is to refuse a group before the
kernel records a refusal, and nothing goes to the kernel here. The deferred items are checked by
`compare_awaiting_helpers` at the end of the body. The identical body was kernel-checked when the
original was admitted.

### 11. Cache and hash interactions (checked; no finding)
- Reuse is limited to definitions the declaration names, plus the lifted matches reached from
  their bodies, and theorem-owned helpers are excluded. So every reused helper is reachable from a
  definition body that is in its unit's interface digest (`cache/mod.rs` `digest_prep` and
  `encode_pass`: only `proof_hidden` bodies are sealed out).
- The new cross-unit reference is covered by the dependency's digest, as references to helpers in
  unfolded goals already were.
- Hash snapshots: every removed line duplicates the hash of a kept one, and no caller hash moves,
  which agrees with the claim. `Main.split` (in the new
  `hash_stability__match-repeated-in-statement.snap`) now references `reach.%match1`, a member of
  `reach`'s group. That is a hash change for the theorem, which is migration and doesn't count.
- The `match-helpers-print-alike.snap` header change (`source:` path) is unrelated snapshot
  metadata churn. Harmless, but worth knowing it rides along.

### 12. Minor
- `lib.rs:3574-3580`: the `retain` with an external counter is correct but opaque. A
  `split_off(warned)` then filter then extend would read better.
- `local.rs:597-604`: `in_lets` keeps out a draft whose context `let` holds an unfinished,
  non-pending `match`, but *not* one holding a pending (owner-calling) `match`. The comment says
  that one "is never worked out with it". If that is wrong, the result is a batch error inside
  `preadmit`, which `local_retries` turns into the original error with a draft note. So it is safe
  but untested; a probe would settle it.
- `reuse_helper` doc comment has a line over the usual width (the `docs/proposals/…` line);
  `cargo fmt` doesn't wrap comments.

## Not checked
Nothing was built or run. The claimed probe results (t3, t6, t10, t13), the hash snapshots and
the day 3 behaviour are taken from the ticket and the diff. Scenarios 1, 3 and 4 are reasoned from
the code, not reproduced.

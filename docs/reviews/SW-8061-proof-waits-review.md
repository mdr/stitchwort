# SW-8061 review: an automatic proof waits for what it mentions

Reviewed: `lane/SW-8061`, commit 1827a45edc (`crates/elab/src/auto.rs`, three
examples, `docs/syntax.md`). Independent of its author, 24 Dec 2026.

**Verdict: merge.** No program that checked is refused, no accepted program
changes its value, nothing reaches round the kernel, and the step counts on
the two SQL files are identical. Three small things to follow up, none
blocking (the first two as exact edits below).

Compilers compared: the lane's release build (rebuilt from the commit for
this review) against `ver-batch42` (main's library) for accept/refuse and
messages, and against `ver-batch41` with the lane's own library for terms
and steps: the lane branches from batch 41, so the batch 41 compiler and the
lane's read the same library and the definition numbers in raw terms line up.

## Findings, by cost to a user

### 1. More bodies now take the first way, which copies a `let`'s value into a call (not new, wider reach)

Where a body used to fail the first way and be checked again by
`propositions_retried`, it now succeeds the first way. The first way already
had a habit the second doesn't: a variable bound by a `let` whose number type
is still open is written into a call as the `let`'s value, not as the
variable. So the commit message's "the hashes moved because of the decider"
is not the whole story for the first test of `named-if-literals.sw`: its
`SafeNat.ofBounded grams light` is now `SafeNat.ofBounded 1200 light`.
With a value that costs something the copy is a second computation:

```
import Std (Nat, SafeNat, Bool, List)

def listed: Bool :=
  let weights := [600, 600]
  let grams := weights.sum
  if light: grams ≤ 30000 then (SafeNat.ofBounded grams light).value == 1200 else False
```

`dev term --raw Main.listed`, the first explicit argument of `ofBounded`:
batch 41 `Var(1)` (`grams`); lane `App(App(App(Def(1110) Nat) Def(656)) (Ann (Var 2) (List Nat)))`,
that is `weights.sum` again. Both check, both give the same value. It is the
first way's behaviour, not this change's: batch 41 does the same with no
automatic proof in sight (`def bounded [k: Nat] (n: Nat) (b: n ≤ k): Safe`,
same body: `600 + 600` written out as the argument). Worth its own ticket
(the first way should keep the variable); this lane only makes more programs
meet it. In the example's own files nothing else differs: see question 3.

### 2. A waiting proof's first message leaves the declaration's "stuck on a goal" flag set

`Decl::stuck_on_goal` and `Decl::failed_mentioned` are set when a message is
rendered and are not part of `undo::Snapshot` (the body retries in `lib.rs`
save and put them back by hand; the new wait doesn't). So a first search
whose message showed a term stuck on an open goal marks the declaration even
if the proof is then found:

```
def hole: Nat := ?
def holed (field: FieldOf row a) [auto plain: field.steps.length + hole = 1 + hole] (x: a): Change row := { n = 1 }
def small (n: Nat) [auto fits: n ≤ 3]: Nat := n
def a3: (Change Parcel, Nat) := (holed (.owner) "eve", small 7)
```

Lane: no error for `a3`, only "1 declaration can't be checked until a goal is
filled: Q5.a3 needs `hole`'s goal". Its one real error, `7 ≤ 3` is false
(shown for the same line without `hole`: `[E-AUTO-FALSE] 7 ≤ 3 is false, so
Q5.small can't be called`), is hidden until the goal is filled. Batch 42 says
the same sentence about `a3`, for its own reason (the proof was stuck), so
nobody is worse off than before; it is state that outlives an undone search.
Fix: read the two flags before the search; when the proof waits, put them
back and keep the pair the message set beside its `Diagnostic` in `searched`
and `waiting`, setting them again only where that diagnostic is returned.

### 3. "Two searches at most" rests on the search leaving nothing behind (not demonstrated)

On a failure, `proof_waits` is asked before `before.restore`, so it reads the
proposition with whatever the failed search solved and the obligations and
queued checks it made. If a failed search ever left the proposition
mentioning one of its own leftovers, the proof would wait, be found to
mention nothing next round (after the restore), be searched again, and wait
again: each turn sets `progress`, so only the step budget would end it
(`E-RESOURCE` in place of `E-AUTO-STUCK`). I couldn't make it happen: a
conjunction whose left side is proved by a hypothesis that solves an unknown
and whose right side is stuck (`q4.sw` below) reports at once, since the
search undoes its own parts. But `undo.rs` asks every retry site for its own
argument that it ends, and this one's is a property of `prove`, not of the
loop. One flag makes it true by construction:

```rust
                let mut again = false;
                if let Some(m) = own.filter(|m| searched.contains_key(m)) {
                    …
                    searched.remove(&m);
                    again = true;
                }
…
                        if e.kind == Kind::StuckGoal
                            && !again
                            && let Some(m) = own
```

### 4. Comments that tell the history

Two places describe the old version, which the comment rule leaves to the
commit message. In the loop: "A proof's error first, and as an error: it was
the one reported before proofs could wait, when its search failed ahead of
an instance giving up." Suggested: "A proof's error first, and as an error:
its search was the one that failed; the instances beside it only wait." In
the module doc: "the error of its first search is reported, as it was before
proofs waited" → "the error of its first search is reported"; and "(two
searches at most, …)" should name what makes it so once the flag above is in.

## The seven questions

1. **Undo.** The search runs between `Snapshot::take` and `restore`, which
   covers the metavariables, obligations, queued checks and their resumption
   log, noted goals, local types, references, steps and lint facts. Outside
   it: the two declaration flags (finding 2, demonstrated), the session's
   search counters (`counted_search` counts the proof twice: statistics
   only), and warnings, which `undo.rs` says an attempt keeps on purpose. I
   found no leaked metavariable, queued check or obligation: every probe
   that waits and then succeeds or fails gives the term or message a direct
   search gives.
2. **Cycles.** A proof waits only after a search that failed as stuck, and a
   failed search is undone, so nothing can be waiting for what that search
   would have solved: anything that needed the proof's side effects never
   got them before either. A proof found at the first search is kept, as
   before. Two proofs that mention each other (`dep` in `p3.sw`) both wait
   and both are found once the section settles. The loop ends because a
   waiting proof makes no progress: with nothing else moving, the first
   waiting proof's first error is returned. When what it waits for never
   comes, the message is the old one or better: record never known, same
   `E-AUTO-STUCK`; inner instance missing (`Checked (Nat, Text)`), batch 42
   says `can't decide (written "b").count = 2`, the lane says
   `[E-INSTANCE-NONE] no Q2.Given instance for Text`, the real cause.
3. **The pre-empted retries.** `STITCHWORT_RETRY_METRICS` on the example:
   batch 41 fires `propositions_body` for six bodies, the lane for three
   (`ofLocal`, `ofPerformed` and the first test no longer). Raw terms of all
   four moved hashes, spans stripped: `ofLocal`, `ofPerformed` and the first
   test are character for character the old terms with the decision
   `n => Def127 n 30000` replaced by `n => Def512 Nat Def521 n 30000`, the
   form `ofLiterals` has in both compilers; same proposition, same proof
   argument; the first test also has `1200` for `grams` (finding 1). The
   second test's term is identical: its hash moves because `ofLocal`'s does.
   Both compilers pass both tests, and `theorem: ofLocal = 28800 :=
   byComputing`, `:= byDecision`, `ofLocal = ofLiterals := byComputing` and
   a call with `[auto p: ofLocal ≤ 30000]` check under both. Eight variants
   of a named condition with literals (twice in a body, nested, in a lambda,
   in a list, in a `match`, a conjunction, false): same results and values,
   except the conjunction (`if h: grams ≤ 30000 ∧ 5 ≤ grams then within
   grams h.left`), which batch 42 refuses as stuck and the lane accepts. I
   found no program the retry rescued that the lane refuses. The risk that
   remains is the general one: the first way going on after a wait and
   running out of steps, which no retry follows; not seen.
4. **Proofs only.** By type: `Obligation::is_proof` is `mark_of_type(goal) ==
   Proof`. `[auto plain: Plain field]` with `def Plain … : Prop :=
   field.steps.length = 1` waits and checks. `[auto k: Nat]`, `[auto d:
   Decidable (…)]` and a record with a number and a proof (`Sized
   field.steps.length`) don't wait: same `E-AUTO-NONE` as batch 42. A
   proposition that is itself an unknown (`[p: Prop] … [auto proof: p]`)
   checks under both as before.
5. **Cost.** `check --no-cache --timings`, steps per declaration, batch 41
   against the lane, same library: `examples/accept/sql-service.sw`, the 14
   declarations in both tables total 106,675,487 steps in both, each row
   equal, 2,385,374 nodes in both; `Sql/OverPostgres.sw`, 13 common rows,
   92,180,474 in both, 1,701,119 nodes in both. A snapshot and the
   obligation's context (cloned now, moved before) cost no steps, so steps
   can't show them; both are a handful of lengths and shared pointers per
   proof search. A proof that waits costs one more search and one read of
   its proposition per round.
6. **Codes, text, names.** The new decision is on `e.kind ==
   Kind::StuckGoal`. The `(span, message)` key into `if_retry_failed` on the
   same path was there before. No generated name appears in any message the
   probes produced.
7. **Comments.** The module doc's account of the order matches what the code
   and the probes do, including "a default doesn't settle a waiting proof"
   (`ofLiterals` still takes the retry). The history phrases are finding 4.
   `retries.rs` lists "nineteen sites" that elaborate again; a second proof
   search isn't elaboration, so the list stands, but the wait has no counter
   of its own.

Does anything reach round the kernel? No: a proof found, at the first search
or the second, is unified into the obligation's unknown and goes to the
kernel in the declaration's term as it always did. The change is in when the
search runs.

## Also seen, both compilers (for a ticket)

`[1, 2].map (k => hyp (.owner) 1 "eve")`, where `hyp` has `[auto plain:
field.steps.length = k']`: the search takes the lambda's own `k`, whose type
is still open, as the proof, and the list literal is then refused,
"expected `1 = 1`, but this has type `Nat`", pointing at the `1` in `[1, 2]`.

## What was run

Sixteen probe files under both compilers (`p1`–`p8`, `q1`–`q6`, the example
with theorems added, the ticket's `sql-places.sw`), in
`/private/tmp/claude-550/s/318779087158/scratchpad/lane-8061-review/`.
Tests, from the lane's built binaries, filtered with `EXAMPLES=auto-waits,
named-if-literals,field-value-plain-only,interface-auto-parameter,data-auto`:
`examples::accepted_examples_check`,
`examples::rejected_examples_fail_for_the_expected_reason`,
`hash_stability::examples`: all pass. Not run: any whole suite, the prelude
and project hashes, the library check, clippy.

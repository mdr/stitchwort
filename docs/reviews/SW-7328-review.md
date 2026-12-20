# SW-7328 review: sealed computations admitted early with their owner's batch

Reviewed: `lane/SW-7328`, commit `20b857a476` (board commit `92e2837c00`),
against its base `22c0193e7d`. Reviewer: Opus (paper lane: read, probe,
targeted tests, no code changes), 20 Dec 2026.

## Verdict: merge

Nothing new is trusted, nothing accepted today is refused in what I could
test, and the one term-level change for programs accepted today is a fix:
helper *names* (`%matchN`) of a body with a retry now come out as they do
without the retry. No fixes needed. Three small follow-ups at the end; none
needs to land first.

What was and wasn't established:

- **Measured**: `hash_stability` `prelude`, `examples` (every example: the
  default profile is the broad tier, which takes all of them) and
  `projects` pass on the lane against the base's snapshots. So no hash or
  helper name of any accepted example, example project or the prelude
  moved, and every accepted example still loads.
- **Measured**: the new example on the main checkout's binary gives the 8
  refusals the lane reports (7 `E-LOCAL-DEFINITION`, 1 `E-MATCH-MOTIVE`,
  one per `…Retry` shape); the lane accepts the file.
- **Measured** (parent build vs lane build, `hash_stability::dump` on a
  probe project): an accepted-today shape whose helper names change, and
  how (Q2 below).
- **Not checked**: `aoc/`, `games/rogue`, `tools/fmt` and std beyond the
  prelude (whole-project checks are outside a lane's budget). A text search
  finds no body there with both a local definition and a body-level
  `byComputing` except `aoc/.../Year2026/Day10` `parseRegions`, whose
  `byComputing` is inside the local definition `parseRegion` (`inside`, a
  path this change leaves alone). Overmind's rolling check covers the rest.

## Q1. Is anything trusted that wasn't before? No

- **Same code path.** `preadmit` hands the chosen sealed drafts to the same
  `resolve_batch` the end of the body uses. There each is declared by
  `declare_helper`, made opaque (`opaque_helper`, then `mark_opaque`) and
  given its `unfolding` list (`set_unfolding`) by the block at
  `lift.rs` ~1903, which has no early/late switch, and is admitted through
  the kernel like any helper. The goal is closed and the body is `Refl`, so
  nothing in it depends on when it is admitted. Opaque helpers are never
  candidates for `reuse_helper` (`!def.opaque()`), so early admission
  can't make one stand for another.
- **`admitted_sealed` can't make a wrong term accepted.** It returns
  `Def(helper)` applied to its captures only when the helper's type
  converts with the goal (`conv_now`: pure conversion, no metavariable is
  solved). Any helper whose type is the goal proves the goal, so even a
  "different computation" with the same statement is a correct proof; and
  the owner's body is still kernel-checked with that call in it, so a
  mismatch the elaborator missed would be a refusal, not an accepted wrong
  term.
- **Picking the helper.** Filtered by owner key *and* span (`m.owner ==
  owner`, `m.span == cx.span`), then by type. Span collision across owners
  is excluded by the owner key; several goals at one span (the same text
  elaborated at different goals) each get their own entry, and the goal
  check picks the matching one (the `sealed` list is a `Vec` for this).
  Nested owners: `admitted_sealed` returns `None` unless the owner stack has
  exactly one entry, so inside a local definition's body it never fires,
  and a sealed computation inside a local definition (including its
  signature, `within(l.whole, …)`) is never put in the list (`sealed[i]`
  requires `!inside`). If the helper's captures no longer match
  (`admitted_call`, shared with `admitted_match`), it is drafted afresh, as
  a `match` is.

## Q2. Do terms or hashes change for programs accepted today?

**Declaration hashes: none observed. Helper names: yes, in one rare shape,
and the new names are the right ones.**

On the base, a body sealed computation was never a candidate and, when left
out of an early batch, was not ranked in `others`. So in a body that
retried, a `match` admitted early was numbered as if the sealed computation
before it weren't there, and the end-of-body batch then numbered the sealed
computation around it. Probe (`withRetry` retries; `noRetry` is the same
body without the retry):

```
def withRetry (xs: List Nat) (b: Bool): Nat :=
  def weight (x: Nat): Nat := 1
  keep 3 byComputing + (match b with | True => 1 | False => 0) + (match lightest: xs.minBy weight with | None => 0 | Some c => c)
```

| | sealed proof | `match b` | trigger `match` |
|---|---|---|---|
| base, `noRetry` | `%match1` | `%match2` | `%match3` |
| base, `withRetry` | `%match2` | `%match1` | `%match4` (no `%match3`) |
| lane, both | `%match1` | `%match2` | `%match3` |

Each helper's hash and the owner's hash are the same on both builds; only
the names moved (and the base's gap at `%match3` is gone). So choice 2
makes numbering independent of the retry, which is what `keys` promises.
The shape needs a retry *and* a body sealed computation that is not in a
`let` some later draft sees, before an early-admitted `match`; none of the
examples or example projects has it (the snapshots didn't move), and the
search above found none elsewhere.

Admitting sealed computations early also lets drafts that the `in_lets`
rule used to keep out be admitted in the first round instead of drafted in
the second, which may give a `match` other captures (SW-7327 §5 says the
same). In accepted-today programs such a draft could only be one whose
`let` holds a sealed computation while the program still retried
successfully; the snapshots show no instance. Migration cost doesn't count
(D2303) in any case.

## Q3. Choice 1 (sealed computations alone don't trigger admission): sound

It only ever admits less, and it is exactly the base's behaviour when no
other draft is a candidate: the base never made sealed drafts candidates,
so a round with nothing else chosen admitted nothing there too. The
progress check in the retry loop (`Preadmitted::len()`, which doesn't count
`sealed`) agrees: a round can't be counted as progress by sealed helpers
alone, so no retry loop can spin on them. The check runs after the
`needed` filter, and a sealed draft refers to nothing, so a lifted proof
can't be the "something else" without a non-sealed chosen draft calling it.

Programs refused for another reason: when nothing else is admitted the
`left` explanation is unchanged too (the sealed entries skip the
`call_owner`/`unfinished` flags), so the error is the base's. Measured with
three refused probes (a type error in an arm after a sealed `let` and a
local definition; the same with no local definition; a sealed `let` beside
a lambda with a type error): the same error, same place, on both binaries.
Where something else *is* admitted, a refused program can now get its real
error instead of `E-LOCAL-DEFINITION`; that is the fix itself.

## Q4. No narrowing (D3688)

No proved tool's scope is touched. As a language change, a round now
admits a superset of what it admitted; a refusal could only come from
something admitted early breaking a later attempt. For the sealed helper
itself that can't happen: if `admitted_sealed` doesn't fit, the draft is
made afresh, and it then counts as `again` (neither candidate nor pending),
the same state the base gave every sealed draft. For a `match` now
admitted earlier, the exposure is the one SW-7316 and SW-7327 already
named (rows, handled by `declining`; decisions, by SW-7316). Every accepted
example and example project still loads (`hash_stability`), and the
`let-match`, `early`, `unfolding`, `abstract-` and `local-def` examples
pass.

Extra probes: two sealed computations with different goals, each in a
`let` the local definition uses (`two`), and a sealed `let` used by a
local definition that has its own sealed computation (`nested`), are
refused on main and accepted on the lane; a sealed computation in a local
definition's default argument (`inType`, `inside`) is accepted on both.

## Tests run (in the worktree, 2 threads, `nice -n 19`)

| Command | Result |
|---|---|
| `task test:example NAME=sealed-computation-early-admission,let-match,early,unfolding,abstract-,local-def` | 7 passed |
| `test:one` `stitchwort-driver` `elaboration` `/admitted\|retry\|unfold\|sealed/` | 4 passed |
| `test:one` `stitchwort-elab` lib `/scan_tests::\|undo::tests::/` | 17 passed |
| `test:one` `stitchwort-cli` `running` `/examples::soundness/` | 1 passed |
| `test:one` `stitchwort-driver` `library` `hash_stability::(prelude\|examples\|projects)` | 3 passed |
| `hash_stability::dump` on a probe project, base build and lane build | compared above |

## Follow-ups (not blocking)

1. **`Preadmitted::is_empty` ignores `sealed`** (and `proofs`, already):
   `state/decl.rs` uses it in the check that a declaration's state was
   reset, so a leaked `sealed` entry wouldn't be caught. `clear()` does
   clear it. One line if wanted: a separate `is_clear` for the reset check.
2. **`PreadmittedMatch`'s doc** ("A `match` of a declaration's body
   admitted early") now also covers decisions, lifted proofs and sealed
   computations; worth a word.
3. **The numbering probe above as a hash snapshot**: the `withRetry` /
   `noRetry` pair in an accept example would pin choice 2 (helper names
   independent of the retry); today nothing in the corpus exercises it.

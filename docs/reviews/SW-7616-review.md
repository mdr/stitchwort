# SW-7616 and SW-7639: review of the word bound on `rewrite`'s and `search --at`'s reads

Fable, 23 Dec 2026, independent of the builder (Opus). Branch `lane/SW-7616`
at `02142ba18b` (code) over merge base `8fb8bad576`. Nothing in the code was
changed by this review.

**Verdict: merge.** No program was found that checks on the base and fails,
or checks with a different term, message or set of goals, on the branch, at
the normal limit or with `STITCHWORT_READ_WORDS=3`. The fix is narrower than
the tickets' titles: several plain shapes about the same huge call still
hang, as they do on the base (finding 1). Those want a follow-up ticket, not
a change here.

## What was compared

Compilers: `lane-7616/stitchwort-before` (the merge base, built 16:22) and
`stitchwort-after` (`cmp`-identical to the worktree's
`target/release/stitchwort`; the three sources touched after that build
differ from the builder's `fix.patch` only in white space). Every run was
under `capped-ns.sh 1500`.

Probe files are in `docs/reviews/SW-7616-probes/` (`.sw.txt`, so the
pre-commit formatter leaves them alone; copy to `.sw` to run):

| File | What | Result |
|---|---|---|
| `small.sw` | 77 theorems, small numbers | words are only counted for numbers over 64 bits, so `READ_WORDS=3` forces nothing here; all four runs identical |
| `big.sw` | the same scaled to 10^23, and 40 more (`q01`-`q40`): hypotheses, lemmas with and without arguments, `<-`, two rules, `at`, `repeatedly`, under a binder, a dictionary (`Add a`), records, lists, text, `if`, false claims, `?` after a rewrite, an unknown witness | `check` messages (561 lines, 36 errors and 6 goals among them) and `dev term --type` of all 117 (559 lines) byte-identical across base/branch × normal/3 |
| `hid.sw` | a left side whose read passes the forced limit, with a copy of it in the goal written out as its unfolding | at 3 the search as written answers "incomplete" and the usual search runs; terms identical to the base |
| `tower.sw` | `gap 23` (`2^(2^23)` squared: 5.7e9 words by the schoolbook count, a few ms in fact), so the real limit is passed by a program that checks today | 8 of 9 check on both with identical terms; `t9` is `E-UNSOLVED` on both |
| `huge.sw` | 17 theorems about `past 40 3 n` | branch only (the base hangs): see finding 1 |
| `goals.sw` | 8 ordinary goals for `search --at` | identical output and times at the normal limit |

Whether a probe reached the new code was read from
`STITCHWORT_REWRITE_METRICS`: on `big.sw` at 3 the branch makes 5 more
searches as written than the base (`p60`, `q07`, `q08`, `q25`, `q28`: the
ones whose goal has a call left as a call that computes on big numbers) and
takes 10 more steps in two (`q09`, `q10`). So most of the 117 probes pin
"nothing changed off the new path", and a handful exercise it. That is thin
coverage of `huge_as_written` succeeding; `huge.sw` and `tower.sw` add it.

Also run on the branch:

- `stitchwort-driver::elaboration`, tests matching `/rewrite/`: 6 of 6 pass
  (`at::a_lemma_in_a_rewrite_is_a_reference`,
  `at::hover_on_the_words_of_a_rewrite`, two `lints::`, two `nesting::`).
- `check --std --no-cache`, base against branch, real seconds: `Doc/Words`
  3.37 / 3.41, `Float/Theory` 5.93 / 5.91, `Parse/Runs` 7.91 / 8.14. No
  difference beyond noise.

## Findings

### 1. Medium: the same call still hangs in four plain shapes (not a regression)

Each of these, after the test file's `past`, runs until stopped on the
branch (8 s, memory growing about 25 MB a second) exactly as on the base:

```
theorem p38 ∀ (n: Nat): past 40 3 n + 0 = past 40 3 n := rewrite Nat.addZero
theorem p39 ∀ (n: Nat): past 40 3 n + 1 = 1 + past 40 3 n := rewrite Nat.addComm _ 1
theorem p95 ∀ (n: Nat) (h: past 40 3 n = 3): (∃ (m: Nat) => past 40 3 n + m = 3 + m) := Witness _ (rewrite h)
theorem p97 ∀ (n: Nat) (h: past 40 3 n = 3): past 40 3 n + 1 = 4 := rewrite repeatedly [h]
theorem p98 ∀ (n: Nat) (h: past 40 3 n = 3): (if 3 ≤ n then past 39 9 n else 3) + 1 = 4 := rewrite h
```

`p38`-`p40` and `p95` are the stated limit of the design (a rule or goal
with an unknown takes the old unbounded read). `p97` is not: rule and goal
are closed, and `rewrite repeatedly` has its own reads that the change did
not reach. `p98`/`p99` (the left side one unfolding step away) hang too.
The commit's first line, "no longer takes all memory", overstates this; the
ticket should stay open or get a follow-up for `repeatedly` and for rules
with unknowns (a lemma applied to `_` is the common way to rewrite).
Repro: `stitchwort check` of the header of `huge.sw.txt` plus one line.

### 2. Low: `search --at` gives up a whole tried proof at `READ_WORDS` in total

`check_proof_at` now allows `READ_WORDS` words across the whole proof, not
per read. At the forced limit the lists shrink (`goals.sw` goal 3: 20 lines
to 7, goals 4, 6, 7 likewise, exit 1 instead of 0); at the real limit all 8
are identical. A goal whose honest proof does over 2e9 schoolbook words
(numbers of a few million bits, milliseconds of real work, as `tower.sw`
shows) loses suggestions it has today. Only suggestions, and the bound is
the point of SW-7639, so this is a note for the ticket, not a blocker.

### 3. Low: steps after a bounded read gives up

`tower.sw` `t3` takes 2331 rewrite steps on the branch against 602 on the
base (the bounded read, then the unbounded one, several times over); same
term. I could not turn this into a new failure: with a step-heavy call
beside the big number (`burn N + gap 23`, N from 1e6 to 1.6e7) base and
branch fail at the same N with the same codes (`E-REFL`,
`E-REWRITE-BUDGET`, then `E-RESOURCE` from 2e6), because the steps before
the words run out are few. A declaration would have to spend over about a
quarter of its step limit inside reads that also pass 2e9 words; I have no
example and think none is natural.

### 4. Low: one test asserts little

`a_proof_tried_at_a_goal_with_a_huge_call` asserts only
`checked.is_err()` (plus the word count): it would pass if `algebra` failed
there for another reason. The word count is what fails without the fix, so
the test does its job; naming the expected error would make it sharper.

## The six questions

1. **Accepts less, or differently?** Not found, in 126 small and big
   probes, 4 hidden-copy and 9 real-limit ones, with terms compared. By
   reading: every new early answer is guarded by
   `written_without_unknowns` on goal and rule (`huge_as_written`,
   `closed_as_written`, `has_unsolved`, `unsolved_in`,
   `no_candidate_for_huge`) or falls back to the old read. `steps_at_once`
   answering "differ" only sends the goal to the search as written, whose
   result the motive check and round trip still vet. The "no metas in the
   store" test in `stuck_on_found` and `find_ready_dictionaries` is
   reached only after a read passed the limit; a found dictionary needs an
   unknown to have been made in this declaration, and a snapshot's restore
   only drops unknowns newer than the values in hand. Not probed directly:
   I found no way to pass the limit there with an empty store and a
   dictionary in play.
2. **`written_without_unknowns`.** It answers no for *any* `Term::Meta` in
   the written form, solved, placeholder (`ELIDED`) or not, and no where
   the form is too big to write, so those err towards the old path. A call
   kept as written shows its arguments, and a definition's body is closed.
   Not audited line by line: that `quote_as_written` never drops a part of
   a value (an erased proof, a closure's environment) that could hold one.
3. **`start_words`/`end_words`.** `limited_words` is the old body cut in
   two with the same four outcomes; I compared them case by case (already
   exhausted, outer ran out too, stopped by this allowance, not stopped).
   `check_proof_at` has no early return between the two calls and nests
   inside `budget.start`/`restore`. A panic between them would leave the
   allowance set, as it would have before the change. The kernel: no
   kernel code calls the new functions, `number_words` is unchanged, and
   the `pretty.rs` change is display only, so what the kernel accepts
   cannot have changed.
4. **False goals.** The new code only chooses which occurrences go into
   the motive; the motive is checked, and the finished term goes to the
   kernel as before. The false claims among the probes (`p27`, `p28`,
   `p36`, `p90`, `p94`, `q10`, `q12`, `q26`-`q28`) are refused in every
   configuration with the same code.
5. **`search --at`.** Same output and same time on 8 ordinary goals (2 to
   33 s each on both); see finding 2 for the forced limit.
6. **Tests without the fixes.** Not rerun (it needs two more builds); the
   builder's `nofix.log` shows all six failing in 1 to 2 s on their own
   assertion ("it computed the huge number"), not on memory or time, and
   passing with the fix. The patch was reverted whole, so it does not show
   which part each test needs.

## Not checked

- `STITCHWORT_READ_WORDS=3` over std or the examples (a sweep; the
  verifier's or Overmind's).
- The driver's `proofs` binary, where most rewrite tests live: the brief
  named `elaboration` only. Worth adding to this batch's verifier.
- The LSP's use of the same paths, `rewrite … at` under the forced limit
  beyond `q22`-`q25`, and wasm.
- `written_without_unknowns` against every `Value` form (question 2).

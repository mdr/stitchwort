# Review of SW-7434: substitution reads back as written

Reviewer: Fable, 22 Dec 2026. Branch `lane/SW-7434`, substantive commit
`d2905f45ce` (`crates/core/src/check.rs`, `docs/core.md`, re-recorded hash
snapshots). The earlier `number_words` default (`249db51ebb`) is reverted on
the branch (`4b62648940`) and isn't reviewed here.

## Verdict

**Merge.** No soundness problem and no narrowing found. Two comment fixes
are committed with this review. One follow-up for the batch's verifier or
Overmind (below): the lane checked std only, so the applications (`aoc/`,
`tools/fmt`, `games/rogue`) are unchecked against this change.

Nothing here needs a decision from Matt, in my view. One thing is visible to
users and worth a line to him (F2): what `.read` gives on a hypothesis
refined by two or more nested matches can now be the outer test's reading
(an `Int` comparison) where it was the inner one (the `Nat` comparison it
computes to). Every program I tried still checks; only a message differs.

## The change

`substitute`, `substitute_in` and `refine_in` evaluate a value's read-back in
the refined environment. The read-back was `quote_folded`, which keeps glued
calls except those that step at once (`matches_at_once`), which it forces to
weak head normal form. It is now `quote_as_written`, which keeps every call.
Nothing else changes: `Unchanged`, the node-by-node `Rebuild`, and the
`Folded` and `Unfolded` modes of `reread_in` and `reread` are as they were.

## 1. Soundness

Argument. The kernel's values are unchanged in meaning: the only difference
is which term denoting `v` is evaluated in the refined environment, and
`quote_as_written` is an established read-back (already used by the kernel
for a cast's ends, `check.rs` line 1556, and across the elaborator) whose
term `f args` evaluates, glued, to the call `f args'`, which means its
unfolding. A call kept where the old code stored the unfolding can't make
two things equal that weren't: everything that takes a value apart forces
first. I checked the consumers of substituted values for one that looks
without forcing:

- `unify_index.rs` (`solve` calls `substitute`): both sides are forced before
  they are taken apart (lines 178-180, 334-335), so a constructor clash is
  never decided on an unforced call, and a kept call can't make a branch
  look impossible.
- `determined.rs` (rebuilds of erased index-determined fields, a run-time
  matter): `branch` forces the scrutinee's type; `succs_around` doesn't
  force, but it looks at a variable solved by index unification as `Succᵏ f`,
  a value built by the constructor's own index, never a read-back call. The
  other route reads back with `quote_folded`. Probe `p3.sw` (below) runs a
  twice-refined match that rebuilds two determined fields: same output on
  both binaries.
- `check_case`, `check_num_case`, `sort_of`: read back with `quote_folded`
  or force, as before.

Opacity: a call written back and evaluated again where its definition is
sealed is a neutral, which only loses equalities; and that already held for
every call that didn't step at once.

Evidence:

- `examples::soundness_examples_fail_for_the_expected_reason` (the whole
  soundness set, one test): passes on the branch.
- Negative probes (`n1.sw`), each through two nested refinements so that the
  hypothesis or index is a kept call: a wrong arm for an indexed family
  (`VCons x VNil` where the index is `len2 [a, b, ..more]`), a missing
  possible arm, `()` on a hypothesis that isn't absurd, and `byComputing` on
  a false equation. All four refused on both binaries, with identical
  messages.

## 2. Narrowing (D3688)

Where the two can differ. On main, a call that steps at once and mentions
the matched variable, or sits in a closure (a function-type hypothesis, a
goal under a binder), was unfolded from the second refinement on. So after
two nested matches a hypothesis read `Succ (len2 [b, ..more]) ≤ 1` inside
the value where it now reads `len2 [a, b, ..more] ≤ 1`. After one match the
two binaries agree, which is why the elaborator already copes with the kept
form.

I tried to make a program that checks on main (release binary of 07:13,
before the SW-7425 and SW-7429 run-time merges, which don't touch checking)
fail on the branch. None did. All of these give the same exit status, and
the same output byte for byte except where noted:

| Probe | What it leans on | Result |
|---|---|---|
| `p1.sw` | `.read` and `.left` on a call that steps at once; `rewrite` whose left side is the unfolded form, in the goal and `at h` | same |
| `p2.sw` | indexed family whose index is the call, impossible arm omitted; a function-type hypothesis applied and found absurd; `arithmetic` from a refined hypothesis; a goal under a binder; arms omitted because a `Bool` test computes to `False` | same, including the `W-UNREACHABLE` text |
| `p4.sw` | `.read` on `Int.leq (NegSucc m) (NegSucc (Succ n)) = False` (the Omega case), passed to `arithmetic` and to a lemma with inferred arguments | same |
| `p7.sw` | `h.read.left` on `xs.all p = True` after one and two refinements | same |
| `p8.sw` | a refined equation used as a `rewrite` rule against the goal written three ways (unfolded, half unfolded, as the call), right to left, and a binder hypothesis after three refinements | same |

Budget: the as-written term is never larger than the call's written
arguments, and conversion forces a kept call when it needs it, which is the
work the old read-back did unasked. The one shape where the new code does
more is in section 5.

Not covered: the lane ran std (through the prelude hash snapshot) but no
application. See follow-ups.

## 3. The four changed prelude hashes

Compared with `dev term --std` on both binaries.

- `Std.Omega.intLeqOfNotLeq`: the arm `| NegSucc m, NegSucc (Succ n) =>
  h.read`. Two refinements. On main `h` had been unfolded to `Nat.leq (Succ
  n) m = False`, and `.read` chose `Nat.leqReadsFalse`: `((Succ
  n).leqReadsFalse m).forward h`. On the branch `h` is still `Int.leq
  (NegSucc m) (NegSucc (Succ n)) = False`, and `.read` chooses
  `Int.leqReadsFalse`: `((-(m + 1).toInt).leqReadsFalse (-(Succ n +
  1).toInt)).forward h`. `Int.LessThan` there is a definition that computes
  to the `Nat` fact, so the two proofs have convertible types. Benign, and
  arguably more regular: it is what `.read` gives after a single refinement
  on main.
- `Std.Parse.optionalFromNoneAfter` and its `%match1`: the readable terms
  are identical; the raw terms differ in one place, where an argument the
  elaborator filled in now holds a call (`App(App(… Def(280) …`, about 130
  lines of the Debug form) where it held the six-line unfolding. Convertible
  by construction. I didn't trace which as-written reader put it there.
- `Std.Doc.Proofs.putStart`: `dev term` wouldn't load it by any name I tried
  (see friction), so this one is unexplained. Its file checks on the branch
  with 249 more term nodes in 588,591, which fits the same cause as the
  `Parse` pair.

So the lane's claim "reads back folded as the same term, and only display
can tell" was too strong: the elaborator's as-written readers can tell, and
terms and hashes move. I corrected that paragraph of `Rebuild`'s doc.

The four `large-hypothesis-*` examples each gain an equation lemma
(`Main.size.eq1`, `Main.unwrap.eq.mkWrap`): by the lane's account, generation that gave up on main
now succeeds; I didn't look into why. Growth, not narrowing.

## 4. `docs/core.md`

Accurate. The new sentence says what changed, why, and that the result is
convertible. Two small things, neither blocking: it names `substitute_in`
only (`substitute` and `refine_in` change too), and the sentence before it
still lists "the values refined on entering a branch" among the
`quote_folded` read-backs before the next clause corrects it.

In `check.rs`, two comments were stale, fixed in this review's commit
(comments only, no rebuild needed):

- `Unchanged::look`, at the `Pi`/`Lam` arm: still said a closure's call that
  steps at once "is then stored unfolded, which shows".
- `Rebuild`'s doc: the "same term … only display can tell apart" claim, as
  above.

## 5. Performance

`check --std --timings --no-cache`, two runs each, `STITCHWORT_JOBS=2`:

| File | main elab / kernel ms | branch elab / kernel ms | nodes main → branch |
|---|---|---|---|
| `Omega/Sound.sw` | 852 / 188, 898 / 214 | 789 / 209, 733 / 181 | 190,293 → 190,297 |
| `Doc/Places.sw` | 4336 / 840, 3576 / 719 | 3553 / 758, 3719 / 768 | 588,591 → 588,840 |
| `Parse/Runs.sw` | 9096 / 2254, 8015 / 1951 | 8044 / 2014, 8353 / 2055 | 1,237,690 → 1,237,727 |

No difference outside run-to-run noise.

The shape that could cost more: a kept call is made afresh at each
refinement that touches it, so its unfolding isn't carried from one level to
the next, where main unfolded one step per level and kept the result. A
match `d` deep whose every leaf forces `f [a1, …, ad]` does `d²/2` steps of
`f` in all where main did `d`. Measured with `p5.sw` (80 nested matches on
a list, a function-type hypothesis holding `cost xs`, each leaf forcing it):
1,598,836 steps on main, 1,681,316 on the branch (+5%), same wall time. Not
a concern at depths code reaches.

The ticket's case, with `tower 5 3`: 1.6 s on main, 0.58 s on the branch.

## Findings

- **F1 (low, fixed here).** Two stale comments in `check.rs` (section 4).
- **F2 (low, visible).** `.read` on a twice-refined hypothesis can read the
  outer test. In a mismatch message the type shows as `-(Succ n + 1).toInt <
  -(m + 1).toInt` where main showed `m < Succ n`. The proof still checks.
  The display of `NegSucc m` as `-(m + 1).toInt` is the unpleasant part and
  is older than this change.
- **F3 (note).** One of the four hash changes (`putStart`) is unexplained.

## Follow-ups

1. Verifier or Overmind: an uncached check of `aoc/`, `tools/fmt` and
   `games/rogue` on the merged tree, since they hold nested matches with
   `.read` and `rewrite` that std's check doesn't stand for. The rolling
   check does this anyway; say so in the merge note so a failure is traced
   here first.
2. Ticket (small): `dev term --std` can't find `Std.Doc.Proofs.putStart`
   (declared `Doc.Proofs.putStart` in `Doc/Places.sw`) under any name tried.
3. Ticket (small, optional): tidy the `core.md` sentence (section 4).

## Tests and probes run

- `task test:one -- -p stitchwort-cli -E 'package(stitchwort-cli) &
  binary(running) & test(/examples::soundness/)'`: 1 passed.
- Probes `p1`-`p8`, `n1` with `check --no-cache` on both release binaries,
  and `p3` with `run`; `dev term --std` (`--full`, `--raw`) on the changed
  declarations; the three `--timings` checks above, twice each.
- Not run: the hash snapshots, the lane's new `tools::dead_branch_big_number`
  test and the core `it` tests (the lane reports them passing; the verifier
  runs the snapshots).

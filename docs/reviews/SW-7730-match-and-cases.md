# Review: SW-7730 and SW-7740, a carried hypothesis in a `match` and `cases` on an empty type

Commit c770048d70 on `lane/SW-7730`, reviewed 23 Dec 2026 on Fable. Paper
lane: no builds. Programs were run with the lane's compiler (built 22:55,
with the std of c770048d70) and with a compiler of main without the change.

## Verdict

**Not as it is. Merge after fixes 1 and 2.** The two halves are independent:
the `match` half could merge with fix 2 alone.

| # | Severity | Half | Finding |
|---|---|---|---|
| 1 | blocker | `cases` | The proof is a bare `Term::Case`, which core allows only at the top of a definition's case tree. Proofs that checked now fail with `E-MALFORMED` ("a bug in the compiler"), and in a type the compiler panics |
| 2 | major | `match` | Every error of the second attempt is reported as the first attempt's `E-MATCH-MOTIVE`, so a wrong arm or a missing arm reads as "this `match` can't be generalised" |
| 3 | medium, not settled | `cases` | A type being declared has no constructors yet and counts as empty. Today that is finding 1's panic; after fix 1 it needs its own test |
| 4 | low | `cases` | `cases` now gives data, not only proofs (`def f (e: Empty): Nat := cases`); not in the docs, probably not meant |
| 5 | low | both | Smaller points: order and hashes, cost, the repeated name, metrics |

Nothing false was accepted in any probe. The kernel refuses or the compiler
stops; the cost is to proofs that worked and to messages.

## 1. `no_values` gives a term core doesn't allow where it is put (blocker)

`no_values` returns `Term::Case(index, d, [])`. Core accepts a `case` only at
the top of a definition's case tree. The commit's example passes because
`cases` is the whole proof there. Where `cases`, `byFacts` or `auto` is a
part of a proof, the term is refused. The other closers avoid this:
`contradiction` goes through `J` and a lifted helper (`family`), `absurd`
through `Void.impossible` and `Void.absurd`.

`no_values` comes before the closer "a hypothesis of the goal's type", so it
takes over every case with an empty variable in scope, including ones a
hypothesis closed before. Each of these checked on main and fails with the
change:

```
import Std (Empty)

theorem both ∀ (e: Empty) (n: Nat) (h: n = 5): n = 5 ∧ n = 5 := Both cases cases

theorem flipped ∀ (e: Empty) (n: Nat) (h: n = 5): 5 = n := (cases: n = 5).flipped

theorem facts ∀ (e: Empty) (n: Nat) (h: n = 5) (k: n = 5 → n < 9): n = 5 ∧ n < 9 := byFacts

theorem void ∀ (v: Void) (n: Nat) (h: n = 5): n = 5 ∧ n = 5 := Both cases cases

type Sized = { size: Nat, small: size < 3 }

theorem sameSized ∀ (e: Empty) (n: Nat) (h: n < 3):
    ({ size = n, small = cases }: Sized) = { size = n, small = cases } :=
  byComputing
```

Each now gives:

```
[E-MALFORMED] Error: malformed core term
  `case` may only appear at the top of a definition
  Note: this is a bug in the compiler, not in your program
```

In a type the term is evaluated on a variable and the compiler panics
(main: `E-CASES`):

```
import Std (Empty)

theorem inType ∀ (e: Empty) (h: (cases: 1 = 2) = (cases: 1 = 2)): 1 = 1 := byComputing
```

```
panicked at crates/core/src/value.rs:4694:17:
internal error: a case outside a definition's case tree got stuck
[E-INTERNAL] Error: Stitchwort panicked (a bug in Stitchwort)
```

In data, a user's mistake that was `E-CASES` is now `E-MALFORMED`:

```
def pick (b: Bool) (e: Empty): Nat :=
  if b then cases else 3
```

What still works: `cases` as a whole proof, as the body of a lambda
(`e => cases`), as a whole `match` arm, and in a record's proof field of a
`def` (`{ size = 7, small = cases }` as the body of a `def`). The commit's
own theorems used inside `Both cases cases` and `(cases: …).flipped` also
check, since the empty variable there is bound inside a split, which is
lifted.

**Fix.** Build the proof through a definition, as the neighbours do: `absurd`
for `Void`; for other empty types a lifted helper as `family` makes, or a
std eliminator (`Effect.noInject` is one for `NoOp` into a `Type`). Add the
programs above as accept examples.

`auto` wasn't shown to regress: its hypothesis closers come before
`by_contradiction`. But `from_rules` comes after, so a goal `auto` proved by
its rules with an empty variable in scope would get the same term. I found
no such program in the time.

## 2. The second attempt's errors are hidden (major)

`lifted(…).map_err(|_| e)` replaces every error of the match checked without
the carried column by the first attempt's error. So once a `match` qualifies
for the second attempt, any mistake in it is reported as "the type of one
scrutinee of this `match` mentions another, which this version can't
generalise", with the advice to write a helper. The docs now say this
`match` is accepted.

With the commit's example (`visit`, `caller` as there), a wrong proof in an
arm:

```
      match Throw.toResult (() => caller token), uncounted with
        | Err error, _ => byComputing
        | Ok user, uncounted => byComputing
```

and a missing arm:

```
      match Throw.toResult (() => caller token), uncounted with
        | Err error, _ => byComputing
```

both give `E-MATCH-MOTIVE` on the whole `match`. The writer of such a proof
gets there arm by arm, so this is the usual path, not a corner. A `?` in an
arm does show its goal, with the hypothesis refined, since a hole isn't an
error. A resource refusal inside an arm is hidden the same way and loses
its kind.

**Fix.** Return the second attempt's error, unless it is itself
`ScrutineesOverlap` (then the first one). Add a reject example with a wrong
arm, expecting the arm's error. Check then that a missing-case message and
its suggested arm are written with all the columns of the source, since the
second attempt counts columns without the carried one. Today that can't be
seen.

## 3. A type being declared counts as empty (medium, not settled)

`g.data(d).ctors().is_empty()` is also true of a type while its
constructors' types are checked:

```
type Bad = | MkBad (x: Bad) (h: (cases: 1 = 2) = (cases: 1 = 2))
```

Main refuses with `E-CASES`. With the change it is finding 1's panic, so I
couldn't see what the kernel says about a `case` with no alternatives on a
type that then gets a constructor. After fix 1 this needs a reject example.
If the kernel accepts it, that is a kernel ticket of its own and `no_values`
must skip a type whose declaration isn't finished.

## 4. `cases` gives data (low)

```
import Std (Empty)

def data (e: Empty) (n: Nat): Nat := cases

def pick (xs: List Empty): Nat :=
  match xs with
    | [] => 7
    | [e, ..rest] => cases
```

Both were `E-CASES` and now check. It is harmless (the arm can't be
reached), but `cases` is documented as a proof term. Either say so in
`docs/syntax.md` or keep `no_values` to goals that are propositions.

## 5. Smaller points

- **Order and hashes.** `no_values` runs before "a hypothesis of the goal's
  type", so an existing proof by `cases` or `byFacts` with an `Empty`, `Void`
  or `NoOp` variable in scope gets a different term. The commit records no
  changed snapshot. I didn't run the hash snapshots (paper lane): the
  verifier should run prelude, examples and projects. Putting `no_values`
  after the hypothesis closers would leave existing terms alone.
- **Cost.** One more pass over every variable in scope on each call, forcing
  each type (a glued call is unfolded, uncached). `ctor_equations` just
  before it does the same over `levels`, which in `auto` is every variable,
  so `auto` pays about one more pass of what it pays already. In `cases` the
  new pass is wider than `visible`. Not measured. The two passes could
  share one forcing.
- **What it doesn't close.** `(p: (Nat, Empty))` is still `E-CASES`;
  `(p: Option Empty) (q: p.isSome = True)` closes after the split. A family
  empty at one index only isn't covered by design (the test is on the
  declaration). I didn't get a program for that one to parse in the time.
- **A repeated name.** `| Some h, h => …` with `h` carried is still refused
  (`E-MATCH-MOTIVE`), though the match written by hand without the column
  checks, with `h` the `Some`'s field. I didn't establish why it isn't
  taken; after fix 2 it will show. `without_carried` should refuse a carried
  name that another pattern of the same alternative binds, with a test.
- **Metrics.** The other retry sites register with `retries::fire`; this one
  doesn't, so `STITCHWORT_RETRY_METRICS` won't count it.
- **`kept_matches`** is restored by the caller after the whole match, not
  between the two attempts. I didn't find a program where it matters.

## What held up

For the `match` half, by program (`f: Bool → Bool`, `h0: f b = True`,
`let h := h0`, `match f b, h with …`):

- the carried name has its refined type in each arm, used as `h` or as `h0`;
- an arm made impossible is reported (`W-UNREACHABLE`, naming `h0`), and
  deleting it as advised checks;
- a guard on an arm (`| True, _ if b => …`) checks;
- a redundant arm is reported on the right arm (`W-REDUNDANT`);
- a carried name inside another scrutinee (`match g h, f b, h with`) checks,
  and as a program it runs with the right results (`7 10` for the probe);
- a `match` on main that was accepted is untouched: the second attempt runs
  only after the refusal.

By reading: the snapshot is taken after `note_match_step`, so the step isn't
noted twice; `restore`, `reset(mark)` and `statement_arms = arms` put back
what the first `lifted` changed, in a workable order. A clause lambda's
scrutinees are its parameters, not `let`s, so they are never carried; not
run.

For the `cases` half: `Empty`, `Void`, a definition that unfolds to `Void`
(`def Never: Prop := Void`), and `byFacts`, each as a whole proof, check.
Std has three types with no constructors (`Empty`, `Void`, `Effect.NoOp`);
`Text`, `Char` and `Bytes` are data with constructors, so none is taken for
empty.

## The examples

- `match-carries-rewritten-hypothesis.sw` tests the one accepted shape. No
  example has an error in an arm (finding 2), a guard, or a program that
  runs.
- `cases-no-operations-left.sw` tests `cases` as a whole proof only, the one
  position where the term is allowed. `Both cases cases` with an `Empty` in
  scope breaks it (finding 1).
- The two reject examples were rewritten to new theorems (`onlyNoToken`)
  with `E-CASES`. I read them and didn't run them.

## Not done

No tests or builds were run. The hash snapshots, the timing of the extra
pass, and an indexed family were not checked.

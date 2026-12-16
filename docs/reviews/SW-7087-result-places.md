# SW-7087 review: where in a result each source sits

Reviewer: Opus (paper lane, read only: nothing built or run), 16 Dec 2026.
Branch `lane/SW-7087` at b9074bb05 (change in 4840f3ea9). Line numbers are
the lane's (`.claude/worktrees/SW-7087`). The previous review of this code
is `docs/reviews/SW-7071-ctor-consume-paths.md`.

## Summary

The change is sound as far as I can read it. A placement (`Placed::at`)
is made in only three places:

- `place` under a `Term::Ctor` (consume.rs:2069-2076);
- `place(below, …)` after a call (consume.rs:2205);
- `follow`'s `Holds` arm (consume.rs:282-285).

Each of these says exactly where the value at `at` sits, relative to the
value being judged. The exception is the cap, which says "at or below
`at`" and turns the root into a `Part`. So every root dropped by
`Meet::Apart` really is somewhere else in the value: on another field, or
under another constructor. The value at the path can't share it. The
"matched field is the argument" rule (`follow` with `rest` empty and
`named` false) keeps a `Param` only where the root sits exactly at that
field. That is the same fact, read through an `Unpack` of an unshared
scrutinee.

Duplicates are still caught where the value is built. Returning one
parameter at two places needs two uses, and `last_use` refuses that
(consume.rs:2342-2355). A use at two places through `if` arms is a union
of placements and is charged on either path. The 3-step cap is
conservative: `Param` becomes `Part`, which is a copy. A `Result` root
kept at a truncated position can only cover a fresh value or ask for more
than it needs (see N2).

The (d) fix is right: `someOf a` matched now relies on `a` itself, not on
`a` at `[Ctor(1,0)]`. On `main`, that path ran through an `Array`,
which has one constructor, so the helper and the counter both gave 0
while the machine copied.

The same kind of mistyped path can still be reached through callbacks,
and a second, unrelated callback hole exists. Both are on `main` too, so
neither blocks this lane (F1, F2). F1 has a cheap guard that would close
the whole class, and I recommend it.

B1 still holds. The cache isn't touched.

## Blocking

None.

## Should-fix

### S1. The new in-place verdict from skipping a field has no machine audit

This is consume.rs:2168 (`Meet::Apart => continue` in a call's result)
and `follow`'s `Apart` (consume.rs:286). It is the one place where the
lane turns a copy on `main` into in place: an argument that is used again
no longer matters when the path leads to another field. For example:

```
type Duo = { left: Array Nat, right: Array Nat }
def duo (l: Array Nat) (r: Array Nat): Duo := { left = l, right = r }
def growLeft (l: Array Nat) (r: Array Nat): Nat := ((duo l r).left.push 1).size + r.size
```

On `main`, `r` used later makes `duo l r` fail its judgement, and the
push is a copy. On the branch, `r` is skipped and the push is `LastUse`
on `l`. That is right on the machine only if the runtime takes `.left`
out of the fresh record without counting the reference that `.right`
holds. None of the nine new pairs exercises it: each of their records
holds a `Nat` in its other field.

Add `growLeft` to `LAST_USE_SOURCE` with these cases (in
`a_time_that_charges_no_copy_makes_none_on_the_machine` and as pairs):

- `growLeft (fresh) (fresh)`: no copy;
- `growLeft a b` with `a` used later: a copy;
- **`growLeft a a`**: the same array for both parameters. The caller's
  `a` is not at its last use at arg 0, so it must be charged, and the
  machine must copy. This is the aliasing case the skip depends on the
  caller to catch.

Add the same for a two-field constructor that isn't a record
(`type Two = | Two (Array Nat) (Array Nat)`, `match two a b with Two x _
=> x.push 1`), which goes through `follow` at consume.rs:2296.

### S2. Other shapes worth a pair each

The three costs agree by construction on what I read. The verdict's path
is the one both `f.time` (`copy_cost` / `copy_helper_cost`) and
`charge_copies` take, and the lane changes neither. These new shapes have
no case yet:

- **Part, then a constructor step.** `slotOf (h: Holder): Option (Array
  Nat) := h.slot`, then `match slotOf h with Some b => b.push 1`. This
  gives `Source::Part(0, [Field 0])` extended by `[Ctor(1,0)]`, so the
  path is `[Field 0, Ctor(1,0)]`: a helper through a record and then a
  constructor. Check it shared, fresh and at last use.
- **The let-bound `someOf`.** `let o = someOf a; match o with Some b =>
  …` (the `Holds` arm of a `Var`, consume.rs:282) as well as the direct
  form.
- **The cap.** A record nested 3 deep (exact, in place) and 4 deep (a
  `Part`, so a copy). Pin both verdicts, so a later change to
  `MAX_PLACE` shows up as a verdict change and not silently.
- **A source at two places through arms.** `if c then { fst = a, snd =
  e } else { fst = e, snd = a }` with a shared `a`: charged on `.fst` and
  on `.snd`.

## Nits

- **N1.** consume.rs:1708-1711: the new guard turns `Root::Result` placed
  below into `NotOwned`, where `UnknownCallback` came before. Only the
  reason changes. Worth one test assertion so the warning text doesn't
  drift.
- **N2.** consume.rs:226-241 (`place`): when the cap truncates a
  `Root::Result`, it stays a `Result` at the truncated position, unlike
  `Param`, which becomes `Part`. That is sound: a value that holds a
  callback's result inside fresh constructors needs only that result to be
  unshared, and `follow` refuses any path deeper. But a reader can't tell
  that it's deliberate. Add one line to the doc of `place` or `Placed`.
- **N3.** A let-bound value loses what the skip gains. `(duo l r).left.push
  1` is in place, but `let d = duo l r; d.left.push 1` is a copy, because
  the `let` is judged at `[]` and `r` used later fails the whole value
  (consume.rs:1380-1386). This costs precision only. Keeping a failed
  argument as a root that fails only when reached would line the two up.
  It's a ticket, not this lane's work.
- **N4.** Placements can add up to about `MAX_PLACE` rounds to a group's
  8-round budget (consume.rs:679). Self-recursion and a 3-member ring both
  settle in 4-5 rounds by hand (`build`: `[a, ..build r]`). The retry
  with `ctors = false` doesn't turn placements off, so a group that fails
  because of them fails twice and becomes opaque. That costs precision,
  not soundness. Mention it in the comment at consume.rs:664.
- **N5.** The module doc's "Where it stops" list (consume.rs:50-57) should
  say that a part placed deeper than 3 steps in a result is a copy.

## Findings (both on `main`; file as tickets)

### F1. A mistyped path through a callback still undercharges (the (d) class)

`callback_param` (consume.rs:1856-1863) and `handed`
(consume.rs:1914-1917) judge the caller's argument for a hands source
`Param(i)` at the callback's path. The hands list drops where in the
handed value the argument sits (`sources_of`, consume.rs:2407, which
ignores `at`). So a HOF that hands over `Some a` or `{ items = a }` makes
the callback's path run into the array itself. Derived from reading, not
run:

```
import Std (Array, Nat, Option)
def hundred: Array Nat := Array.replicate (count := 100) 0
def handSome (a: Array Nat) (f: Option (Array Nat) -> Nat): Nat := f (Some a)
def growOpt (o: Option (Array Nat)): Nat := match o with
  | Some b => b.push 1 |> .size
  | None => 0
def growHanded (a: Array Nat): Nat := handSome a growOpt
def keepHanded (a: Array Nat): Nat := growHanded a + a.size
-- expected: keepHanded.time hundred charges no copy (101 short);
-- the machine copies
```

Here is how it goes wrong:

1. `growOpt` consumes `(0, [Ctor(1,0)])`.
2. At `handSome a growOpt`, `handed` judges `a` at `[Ctor(1,0)]`, which
   gives `Param(0, [Ctor(1,0)])` on an `Array`.
3. `copy_path_splits` accepts it, because `copy_tree` (time.rs:701-716)
   gives 0 for a constructor the data doesn't have.
4. The verdict is in place.
5. `keepHanded` is charged the helper's 0, and the counter's walk
   (reference.rs:201-210) also gives 0.

The lambda form (`fun o => match o with …`) goes through
`callback_param` in the same way. With a record (`f { items = a, … }`)
the path is `[Field 0]` into an array. `copy_cost` refuses that
(E-NO-TIME), but the verdict is still a silent in-place change.

Cheap guard, which closes the class wherever a placement or root is too
coarse:

- in `copy_tree`, refuse a non-empty path at an `Array`, and refuse
  `c >= decl.ctors().len()`;
- in `record`, check that every non-empty path fits the parameter's type,
  not only paths through a constructor (consume.rs:1722-1729). A type walk
  that builds nothing is enough. Reusing `copy_path_splits` for field-only
  paths would also refuse indexed records, which `copy_cost` handles.

The precise fix is to carry `at` in the hands list, as this lane did for
results.

### F2. A lambda returning its own parameter counts as fresh

`callback_result` (consume.rs:1941) and `callback_param`'s `Result` arm
(consume.rs:1870-1874) accept a lambda when `returns_unshared`. That runs
the body with the lambda's parameters as fresh (`Own::Roots(vec![])`,
consume.rs:1979-1985) and never adds what those parameters rely on (the
HOF's hands sources). A HOF whose result is only its callback's result
then makes a fresh value of the caller's argument. Derived from reading,
not run:

```
def apply (a: Array Nat) (f: Array Nat -> Array Nat): Array Nat := f a
def keepApply (a: Array Nat): Nat := (apply a (fun x => x)).push 1 |> .size + a.size
-- the push is judged Fresh (no copy charged); `apply` returns `a`, which is
-- shared, so the machine copies
```

`foldLeft` escapes this for the accumulator, because its result also lists
`Param(init)`. It doesn't escape it for a lambda returning the element:
`foldLeft arrs empty (fun _ x => x)` returns an element of `arrs`, judged
as relying on `empty` only. The fix: `returns_unshared` should return the
roots (the parameters' hands roots, from `callback_param`) instead of a
bool, and `callback_result` should pass them on. This is the more serious
of the two findings: an undercharge with no E-NO-TIME behind it, in
common HOF shapes. I'd confirm it with the probe above first.

## Questions answered

1. **Can a new path judge a shared array unshared?**
   - Not through this lane's rules, given accurate placements, which they
     are, except where capped, and there the root becomes a `Part`.
   - The skip on another field is sound, but it is a new in-place verdict
     with no machine audit (S1). Aliasing of two parameters is the
     caller's job, and `last_use` does it; S1's `growLeft a a` pins that.
   - Aliasing through `let`: a let-bound value's placements are exact
     (`Holds`), and the let's value is judged with full last-use checks.
   - Through `match`: `Own::Field` still refuses any other use of the
     scrutinee in the leaf (consume.rs:2259-2265) before following.
   - Callbacks are the remaining imprecision, both on `main`: F1 (coarse
     roots) and F2.
2. **Do the three costs agree on the new shapes?** Yes, by construction.
   The paths are only shorter and better typed, and time.rs and
   reference.rs are unchanged. The nine new pairs cover direct, let, Part
   then field, and `Some` matched. Missing are the skip (S1), Part then a
   constructor step, a let-bound `someOf`, the cap, and arms (S2).
3. **B1.** Still holds:
   - the retry without constructor paths is unchanged (consume.rs:664-698);
   - `MAX_PLACE` bounds placement depth, and `Step`'s alphabet is finite
     per group, so result placements settle (`build` settles in about 5
     rounds by hand);
   - the B1 example `pushEach` is in the cost audit;
   - placements use some of the 8 rounds (N4).
4. **The check cache.** Not touched. The change alters which `%copy`
   helper keys are made: `(0, [])` in place of `(0, [Ctor(1,0)])` for
   `someOf`, and new mixed keys such as `[Field 0, Ctor(1,0)]`. All of
   them come from the SW-7071 B2 path, where a helper is made only with
   `f.time` and `owner_path` knows `%copy`. Carried-over entries from
   older builds keep the old (undercharging) time functions until a unit
   is elaborated again. That is the accepted E-side staleness of
   check-cache-across-updates.md §5, not new. As with SW-7071 S5, the
   verifier should re-run all of `hash_stability` and the cost audit,
   since time terms change wherever a path got shorter.

## Verdict

**Merge.** S1 and S2 are a few audit cases, best added in this lane
before merging, since S1 covers the one new in-place verdict. F1 and F2
are older holes for their own tickets. F2 first, being the more serious
undercharge; F1's `copy_tree` guard is a few lines and worth doing at
once.

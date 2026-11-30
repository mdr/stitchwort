# SW-5248 review: case-tree comparison in the lint trial

Paper review of `lane/SW-5248` (commits 4037b7006, 9f254d9f5, f71f4347d,
629307591), on Opus, 30 Nov 2026. The question was whether
"convertible" stays sound, meaning the trial never says yes to two terms that
differ. I read the diff, `walk_tree`, `same_trees_of`, `opens_by_tree`, and
the trial's acceptance loop (`trial.rs`, `keeps` and `generated`). Probes
used the worktree's release binary (built 14:06) and main's, on small
projects in the review's scratch folder. No builds.

## Summary

The new comparison, `conv_open_bodies`, looks sound to me. It uses only
rules the kernel already has: congruence of a `case` on conv-equal
scrutinees, branch by branch, with shared fresh field variables; unfolding
of non-recursive definitions; beta for an inlined helper; and record eta.
Levels and de Bruijn indices are handled as in `same_trees_of`. Its only
caller is the trial (`term_diff::convertible`), and nothing it returns is
cached or hashed. Reading a missing helper as its old body is also sound,
because that is delta in the old environment.

The serious problem is in the trial around it, and it predates this lane
(F1, F2). A changed declaration whose name extends an accepted one
(`f.%match1` under `f`) is dropped from the problems, and helpers are
matched across the edit by name. Together, these mean a fix inside a
lifted `match` is never checked. A probe shows it: a construction the
comparison cannot decide is refused at the top level but applied once it
sits inside a helper, on main and on the lane alike. The lane doesn't make
this worse, but it is exactly what "the only thing that stops a rewrite
changing meaning" has to cover.

The lane has no test of a wrong rewrite being refused (F3). The lint's own
rewrites are correct, and no CLI path takes hand-written edits under the
convertible promise, so I could only argue the negative cases.

## Findings

### F1: should-fix (pre-existing; file as its own ticket, high priority). A fix inside a lifted `match` helper is never checked

**Probe:** `p5/src/values.sw`, run with `lint --fix=option-map --dry-run --json`:

```
def e2 (o: Option Nat) (k: Nat): Option Nat :=
  if k == 3 then None else match pick o k with
    | Some n => match n with
      | 3 => None
      | _ => match pick o n with
        | Some m => Some (m + 1)
        | None => None
    | None => Some 0

def e3 (o: Option Nat) (k: Nat): Option Nat :=
  match k with
    | 3 => None
    | _ => match pick o k with
      | Some m => Some (m + 1)
      | None => None
```

`e3` is refused ("its new term isn't convertible with the old"), because a
`match` on a number literal is a `NumCase`, which `walk_tree` gives up on
(`TreeEnd::Other`). `e2` holds the same construction inside
`e2.%match1`, and its fix is **applied**. Main's binary gives the same
result, even though its trial "can't compare a case" at all. The fix is
correct, but nothing checked it.

**Why:**
1. `e2`'s own body is unchanged. It still calls `e2.%match1`, which
   `translate_def` maps **by name** to the new `e2.%match1`. So `compare`
   finds the two bodies the same, and `e2` is accepted.
2. `e2.%match1` itself did change. Comparing it fails, partly because its
   old body mentions `e2.%match2`, which is gone. That name doesn't start
   with `e2.%match1.`, so the lane's fallback to the helper's body doesn't
   cover it. The failed comparison puts it in `changed`.
3. `changed.retain(|… name …| !generated(name, &owners))` then removes it:
   `e2.%match1` "is generated from" the accepted `e2`. The fix goes
   through.

So if a lint ever produced a wrong rewrite inside any lifted `match` (a
match under an `if`, in a clause arm, or after another match), the trial
would accept it. Helper numbering also shifts when an earlier helper
disappears. Probe `p1` (`a3`: two helpers, the first fixed) is refused
for that reason, harmlessly. But it shows that matching by name can pair
an old helper with a different new one.

**Fix (a lane's work):**
- Read every reference to a generated helper (`%match…`) by its old body,
  always: never by name. Its name isn't stable across an edit.
- Drop a changed `owner.%match…` from the problems only when the owner's
  comparison actually inlined its old body. Otherwise compare it on its
  own.
- Add a test: a fix inside a helper that the comparison can't decide must
  be refused, which `e2` above does today.

### F2: should-fix (pre-existing; argued only). `generated()` treats every `owner.` name as generated, user-written ones included

`generated` is "starts with the owner's name followed by `.`". That covers
`f.eq1` and `f.%match1`, but also a user's `theorem bump.spec`, and every
method `Grid.step` of an accepted data type `Grid`. A data type is
accepted (`same_data`) whenever its hash moves only through something it
mentions. If a round ever accepts `Grid` or `f`, a non-convertible change
to a user-written `Grid.*` or `f.*` in the same round is dropped as
generated.

This lane makes more declarations accepted, so the window is wider. I
found no way to get a wrong rewrite into such a round from the CLI.

**Fix:** decide "generated" from the declaration's own record (the
equation and helper declarations the elaborator emits), not from its name.

### F3: should-fix. No test of a wrong rewrite being refused

`every_option_map_hint_is_accounted_for` defines `wrongSmall`, but its
rewrite `(next n).map (k => k + 1)` is correct. All the lane's new tests
are positive.

The brief's negative probes need a convertible trial of hand-written edits.
`trial-edits` has no `--convertible` flag, and the lint never produces a
wrong rewrite, so they can't be run from the binary. They can be written
as driver tests that call `LiveProject::trial(edits, Promise::Convertible
{..})` directly. At least these should be refused:

- the arms swapped (`Some n => None`, `None => Some 0`, against the
  `map`);
- `Some (f x)` against `.map g`, with `f ≠ g`;
- a different scrutinee (`match a` against `b.map f`, with `a` and `b`
  both parameters);
- a helper applied to fewer or more arguments than its lambdas;
- a helper whose old body is inlined, against a different new body.

Each should first be shown passing as written, then failing against a
deliberately wrong `conv_open_bodies`, for example one that skips the
scrutinee comparison. That shows the test can catch something.

### F4: note (argued). The comparison itself is sound

I checked each point the brief raised:

- **Binders and levels.** The parameters are levels `0..k`, and
  `fresh_past(g, 0, k)` raises `reached`; `RestoreReached` puts it back.
  The lambdas peeled with `peel_lams_rc` read `env[len-1-ix]` correctly.
  Constructor fields get `fresh_past(level, n)`, and both sides get the
  **same** variables for the same constructor index. This is exactly
  `same_trees_of`.
- **Binder types.** The lambdas' domain types are not compared. That is
  safe because the declared types are compared first (`compare(old_ty,
  new_ty)`), and each body checks against its type.
- **Inlined helper (beta path).** The path needs a `Lam` head, a peel by
  exactly the number of arguments, and a `Case` underneath. A partial or
  over-application falls through to `has_case_inside` and becomes `Other`,
  meaning "different". Arguments go onto the environment in order, so the
  last one is index 0. The helper body is a top-level definition's, so it
  is closed, and the outer environment underneath it can't be captured.
- **Opening a definition.** `opens_by_tree` requires full application, no
  projection or `J` in the spine, non-recursive (`def.recursive` covers
  the whole mutual group), no `lift_leaf`, no fold or dictionary, and no
  native or float. Unfolding such a definition is delta. Implicit and
  instance arguments are just values in the spine, and a `case` on a
  dictionary record goes through eta rule 2 as in evaluation.
- **Stuck against stuck.** This needs the same data type and the same
  branch count. A non-`Prop` scrutinee must be conv-equal. Branches are
  paired by **constructor index**, so the order of the arms in the source
  doesn't matter, and swapped bodies are compared against each other and
  fail. A missing branch must be missing on both sides. A `NumCase`, a
  leaf against a stuck `case`, or anything else gives `false`.
- **Leaves.** A leaf is evaluated only after `has_case_inside` says no.
  That holds for every leaf that reaches `eval`, those of opened
  definitions included, so there is no stray stuck `case`.
- **`Prop` scrutinees** are skipped, as in `same_trees_of`. The kernel
  already has that rule (full-proof-irrelevance audit, finding B), and
  this adds nothing new.
- **Proof marks.** Parameters are `Unknown`, so rule I never fires on
  them. That is the safe side.
- **Confinement.** The only caller is `term_diff::convertible`. It runs
  inside the trial's `budget.operation(limits)`. Glue and `reached` are
  put back on every path: `unwrap_or(false)` means no early return skips
  the restore. Its answer decides whether a fix is applied and is never
  hashed or cached. `conv_open_bodies` is `pub` in core, so nothing stops
  a future caller from using it in the kernel. A line in its doc saying
  it must not be used there would help.

### F5: note (argued). A recursive declaration is compared by its self-reference to the new definition

The old body of `addAll`, `final`, `follow` or `race` refers to itself.
`translate` turns that reference into the **new** definition, and the check
is then `B_old[f_new] ≡ B_new[f_new]`. Recursive definitions now reach
that check because their bodies have a `case`. It shows that `f_new` is a
fixpoint of `B_old`. That makes `f_old` and `f_new` equal only because the
kernel's recursion terminates, so the fixpoint is unique. `Partial` is the
opaque `Effect.Delay` (docs/core.md), so it doesn't break this. The answer
is right, but it is not "what `theorem _: old = new := byComputing` would
check", as the doc comment and docs/syntax.md say. That theorem would need
induction.

A sturdier version would read the self-reference as an opaque constant,
which proves `B_old[c] ≡ B_new[c]` for every `c`. Worth doing alongside
F1.

### F6: note (argued). The recursion check on helpers misses cycles

`ref_names` refuses to inline a helper whose body mentions itself, but not
a cycle through another `owner.` declaration. Take user-written `f.go1` and
`f.go2`, mutually recursive. If both were missing from the new environment,
`translate` would inline them into each other until the stack overflows.
That is a crash, not unsoundness, and no lint does it today. Use
`g.def(id).recursive`, which covers the whole group, or keep a stack of
the helpers being inlined. With F1's fix, which limits the fallback to
`%match…` helpers, this goes away too.

### F7: note (argued). `held` is reset for every subtree

`conv_open_bodies` throws away the `held` that `walk_open` returns, and
walks each pending subtree with `held = false`. `same_trees_of` keeps
`h1` and `h2`. This is harmless: `opens_by_tree` already excludes natives
and float-bound definitions, which are the ones `eta_held` holds, and eta
rule 2 is sound in any case. But it's a silent difference from the code
it copies.

### F8: note (argued). No memo, so nesting can cost exponential time

`same_trees_of` sits behind `TreeMemo` because of SW-395 and SW-2269.
`walk_open` can open chains of non-recursive calls, and each opened tree
multiplies the pending pairs. The step budget bounds this: running out
counts as "not convertible", which is the safe side. The cost is time
before the refusal, not a wrong answer.

### F9: should-fix (docs). docs/syntax.md still says option-map is always refused

At docs/syntax.md line 832 (lint classes): "A convertible fix is refused,
for now, where the declaration's body (old or new) has a `case` on a
variable … `option-map`'s fix is therefore always refused until the trial
compares them". The lane changed that. The sentence should say what the
trial now compares: case trees walked side by side, and non-recursive calls
and inlined match helpers opened. It should also say what it still refuses:
a `match` on a number literal, a `let` before the `match`, and a `match`
inside a lambda.

### F10: note (probe). Losing `f.eq1` and `f.eq2` can't break a proof in the project unnoticed

Probe `p4`: `theorem bumpSome … := bump.eq2 n` beside `bump`. The `bump`
fix is refused with "would cause an error in `bumpSome` … unknown name
`Values.bump.eq2`". The independent `other` fix in the same run is still
applied.

The trial compares the diagnostics of every namespace, files excluded
from lints included. So no caller in the project is missed, whether it uses
the lemma by name or through `unfold`, `rewrite` or `byComputing`. Code
outside the project is outside the trial, but nothing imports an AoC or
game project today. What remains is a loss of API. After a convertible fix,
`f` has no equation lemmas for future proofs, and the fix report doesn't
mention it. It might be worth a line in the applied entry.

### F11: note (probe). Refused entries mix line numbers from before and after the edit

Probe `p3`: `d5` (lines 27–32 of the original) is reported refused at lines
28 and 29, and also at **22 and 23**. Those are `d5`'s lines after the
round-one edits to `d2` and `d4`, but `d4`'s lines in the file the user
has. This is in the `--json` report, not the trial. Worth a small ticket.

### F12: note (probes). Refusals are conservative, not wrong

For the record, these were refused, each on the safe side:

- a `match` inside a lambda (`p1` `bumps` and `two`: an inlined helper
  case inside the leaf; also `L-METHOD-SECTION`);
- `let j := …` before the `match` (`p1` `a2`);
- a `match` on a number literal (`p2` `b1`, `p5` `e3`);
- helper renumbering (`p1` `a3`);
- `p1` `a1` (`if k == 3 then None else match pick o k with …`). I didn't
  trace this one; it is probably the lifted `%match1` together with the
  `if`'s stuck scrutinee.

These were accepted: a nested match on a variable (`p2` `c1`), a pipe
scrutinee (`p3` `d2`), and a pattern variable shadowing a parameter (`p3`
`d4`). The AoC rewrites in f71f4347d read as correct by eye: `map` where
the arm is `Some (…)`, `flatMap` otherwise.

## Verdict

**Merge after fixes:** F3 (negative tests for `conv_open_bodies`) and F9
(the docs sentence). The lane's own code is sound as far as I can tell.
File F1 and F2 as their own ticket(s), with high priority: they are holes
in the trial that predate this lane, and without them fixed, "convertible"
means nothing for a fix inside a lifted `match`. F5–F8, F10 and F11 are
notes. F11 is worth a small ticket.

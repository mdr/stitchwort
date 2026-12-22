# Review of SW-7440: family-case context read back as written

Reviewer: Opus (paper lane), 22 Dec 2026. Branch `lane/SW-7440`, commit
c08abb984d, against `main` (merge base 74c2bea311). Base binary: main's
release build of 13:02. Main's only commits since the merge base touch
`crates/rt` (SW-7442, SW-7443), so its checking matches the merge base's.

**Verdict: merge.** No fixes needed. Nothing is narrowed (D3688): every
probe and every family-related example that main accepts, the branch
accepts, with the same output apart from the intended label wording. One
probe that main can't finish (killed at 90 s) the branch checks in 0.4 s.

## 1. The lane's argument

It holds. I read `crates/core/src/unify_index.rs` in full. After `enter`
builds the `Scope`, the context (`scope.env`, `scope.types`) is used in
exactly three places:

- **`Scope::flexible`** looks at `env[l]` and asks only whether it is
  syntactically `Neutral(Var l)` with an empty spine. A variable reads back
  as itself either way (`reread_in` over the identity environment), and no
  context value that is not a variable unfolds to its *own* variable, so the
  answer is the same as with the unfolded read-back. (A `let`-bound entry is
  not flexible in either form.)
- **`occurs` / `may_occur`** walk `scope.types[v]` for the variables
  reachable from the side being solved for. `occurs` decides on
  `quote(...)`, which unfolds glued calls itself, so its answer does not
  depend on whether the stored type is written or unfolded. `may_occur`'s
  `value_levels` walks a `Value::Call` through its arguments (the
  definition is closed), so it stays a superset of `occurs`'s variables on
  a written type. I looked for a form `reread_in` produces that
  `value_levels` handles imprecisely: closures, metas and resumptions go
  through `quote`, calls and stuck heads through their spines, `J` casts
  through their motive, base and ends. None found. So an occurs check can't
  newly pass and give an ill-scoped solution.
- **`solve`** substitutes into the context with `check::substitute`
  (`Readback::AsWritten`), as before.

Everything the unifier *compares or takes apart* (deletion's `conv`,
`TypesDiffer`, injectivity, conflict, `peel_succs`) works on the stack:
the parameters, the indices, the constructor's result and fields pushed
from them. Those are still read back unfolded. Context values never reach
the stack except by `solve`'s substitution. A hypothesis that is an
equation on an index (`e: double m = 4`) is not used by the unifier at all;
it is read only later, by `refute_equation`, which computes it as needed
(probe a4/a4b below).

The kernel's `refine_branch` (`crates/core/src/check.rs`) passes its own
context to the same `unify` as it stands, unreread. So the elaborator now
does what the kernel does, and if the two ever disagreed the kernel would
refuse the term: the risk is a confusing error or a refusal, not
unsoundness. Confirmed.

The new comment in `enter` is accurate.

## 2. Narrowing (D3688)

Probes (in a scratch folder; all checked with `STITCHWORT_JOBS=2` on both
binaries):

| Probe | Main | Branch |
|---|---|---|
| `h: Box (double m)`, `v: V Nat m`, `h` returned in both arms at the solved index | accepts | accepts |
| `h` ascribed `Box 0` in arm `N` (needs `double 0` to compute) | accepts | accepts |
| `h` matched at `Box (Succ (Succ (double _)))` in arm `C` | accepts | accepts |
| `e: double m = 4`, only arm `C x (C y N)` written, other arms refuted from `e` | accepts | accepts |
| same with all four arms written | accepts, 3 × W-UNREACHABLE | accepts, 3 × W-UNREACHABLE (new wording) |
| a context entry that is itself indexed: `w: V Nat (double m)` matched inside each arm | accepts | accepts |
| nested family matches: `h: P (double m)` matched inside each arm of `v` | accepts | accepts |
| `Fin n` with `h: Box (double n)` | accepts | accepts |
| std `Vec` with bracket patterns and `h: P (double n)` | accepts | accepts |
| `b: Big (tower 7 3 + m)`, the index `m` solved in each arm | **killed at 90 s** | accepts, 0.4 s in all |

The last row also shows that substituting a solved index into a written
hypothesis type keeps the call (`check::substitute` is as written).

Examples: every `examples/reject`, `goals` (101 files) and `accept`
(102 files) example that mentions `Vec`, `Fin` or declares a `Nat`-indexed
family gives byte-identical `check` output on both binaries. So do the 12
examples whose snapshots contain "which can't hold".

**Soundness set** on the branch:
`examples::soundness_examples_fail_for_the_expected_reason` passed (1.3 s).
The lane's new test and its neighbour
(`dead_branch_big_number::a_huge_number_in_a_hypothesis_*`) pass (1.5 s).

## 3. The moved hashes

Spot-checked with `dev term --std --raw --type` on both binaries:

- `Std.InfiniteGraph.reachesWalk.%match1`: the readable form is identical;
  the raw trees differ in one place, the type of the `edge` hypothesis. Main
  has `Def(180)` applied to the element type and a predicate
  `λy. y = (pair)`; the branch has `Def(181)` applied to the element type
  and the pair itself. That is the membership call kept
  (`(y, w) ∈ graph.edges start`) against its one-step unfolding, as the
  commit message says.
- `Std.Parse.runFromThenCongrTree.%match1`: 121 kB against 104 kB
  flattened. At the first difference main has `Def(4198)` with six
  arguments and a lambda, the branch `Def(4197)` with four: again a call
  kept where main had it unfolded. Across the term the branch has fewer
  `Def` nodes (whole unfolding chains, e.g. 324, 1270, 25, absent), fewer
  `Data` (715 against 843) and fewer `Lam` (145 against 219), and no
  definition appears that main lacks.

So the differences are kept calls against their computed forms.

Nit: both re-recorded snapshot files gained an `assertion_line:` header
line (insta metadata; 9 of 1273 driver snapshots have one). Harmless, and
it may churn on the next re-record; not worth a fix.

## 4. Steps

`check --std --no-cache --timings=all Fin/Fin.sw`, both binaries, per
declaration steps. Only five declarations differ, all up on the branch:

| Declaration | Main | Branch |
|---|---|---|
| `Std.Fin.toNatInjective` | 5294 | 5447 (+153) |
| `Std.Fin.allComplete` | 4266 | 4270 |
| `Std.Fin.anyIntro` | 6457 | 6459 |
| `Std.Fin.toNatLt` | 1398 | 1400 |
| `Std.Fin.toNat` | 523 | 525 |

The pattern: `toNatInjective` has `h: Fin.toNat i = Fin.toNat j`, a cheap
call on the matched variables. It now stays a call after each split, so
whatever reads `h` later (refuting the cross arms `FZero, FSucc _`, and
`Nat.succInjective h`) computes `Fin.toNat (FSucc i)` where main had it
computed once at entry. This is the general trade: a hypothesis whose
type is a cheap call is recomputed by each later reader, a few steps each;
one whose type is an expensive call is no longer computed at all unless
read. +153 steps on a 5,000-step proof is fine. In theory `occurs` could
also quote the same written type once per constraint where main quoted an
already-unfolded one, but it only visits types reachable from the solved
side (field and index variables), and main computed all of those anyway,
so the worst case is a small multiple of main's cost, not new work. I found
no case that gets systematically worse beyond this.

## 5. The W-UNREACHABLE wording

```
here `e` is `double 0 = 4`, that is `0 = 4`, which can't hold
here `e` is `double (Succ (Succ (Succ n✝))) = 4`, that is `n✝ + n✝ + 6 = 4`, which can't hold
```

(main: ``here `e` is `0 = 4`, which can't hold``.) It reads well and is
better: the first form is what the user wrote, at the arm's index, and the
"that is" form shows why it fails. The `Succ (Succ (Succ n✝))` spelling of
the arm's index is a little heavy where `n✝ + 3` would read better; that
is how the substituted constructor prints, not this lane's doing (optional
follow-up below).

No example snapshot moves: the 12 snapshots that contain the label are
byte-identical on both binaries (above), so I didn't run the reject kind.
**Verifier:** the hash snapshots the lane re-recorded
(`hash_stability::prelude`, `hash_stability::examples`), plus
`hash_stability::projects` (term-changing lane, not re-recorded by the
lane), and the `reject`/`goals` example kinds as a cheap backstop.

## Follow-ups

- Optional, low: print a constructor tower `Succ (Succ (Succ n))` as
  `n + 3` in diagnostics (seen in the W-UNREACHABLE label above). Check
  first whether `show` already does this elsewhere.

None needed for this lane.

# SW-7018 review: rewrite under a decided `!=` `if`

Opus paper review of `lane/SW-7018` (commit 419f45af0), 15 Dec 2026.
Scope: `crates/elab/src/rewrite.rs` and
`examples/accept/rewrite-under-decided-ne-if.sw`. The `matching.rs` and
`docs/syntax.md` hunks in a three-dot diff are SW-7011's, already on
`main` (the branch has two merge bases with `main`).

**Verdict: merge.** Two optional follow-ups below, neither blocking.

## 1. No existing term changes, no narrowing

**`check_motive` zonking (rewrite.rs:3314-3325).** Before, a motive body
holding any `Term::Meta` was not checked; now solved metas are substituted
and the body is checked unless an unsolved one remains (or zonking errs,
which still skips). The only motives newly checked are those whose metas
were all solved at check time. Those solutions don't change afterwards, so
the motive checked is the motive the kernel later sees inside the `J`, in
the same context (`kernel_context` zonks the context's types). So a motive
that passed the final kernel check before passes `check_motive` now, and
the attempt that used to succeed still succeeds with the same term. A
motive that fails the check now would have failed the kernel at the end
before, as a hard error; it now becomes `E-REWRITE-MOTIVE` and goes on to
the later attempts. So programs that used to be refused may now be
accepted, or refused with a different message, but nothing accepted
becomes refused: no narrowing (D3688).

I looked for ways zonking could change what is checked:
`specialise_operators` and `specialise_fills`, which `finish` runs before
its own zonk, only rewrite generic operator calls into their instance's
field (definitionally equal) or fill queue placeholders, which are still
unsolved metas at rewrite time and so still skip. Neither can make the
check stricter than the kernel.

Cost: zonking and checking happen only when the body has metas, and the
kernel check is the same one every meta-free motive already gets. The
goal is quoted from a value, so solved metas are usually forced already;
in practice the `Meta`s come from carried proof terms (the rule's proof
with `Eq.flipped`'s implicit arguments), as the lane says.

Small point, not blocking: `_ => return Ok(())` (3323) also swallows a
fatal error from `zonk_keeping`. With `keep = |_| true`, the only error
`zonk_around` raises is the open-goal one, which `keep` already excludes,
so this is harmless today.

**`from_to_y` in the `J` motive (rewrite.rs:2582-2588, 2386-2437).** This
changes the term built by the old last attempt `(No, false, Some(true))`,
not only the new ones. It only matters where a rebuilt argument, read in a
later carried proof's `J` motive (`seen`), mentions the outer motive's `_`
binder. That happens through a nested carried proof whose equation `to_x`
holds `_`. With the old mapping, `_` stayed of type `from = x'` while every
`x'` around it became `y`, so the nested `J` proved its proposition at
`x'` where the surrounding type wanted `y`. That is ill-typed in the `J`
motive, so the kernel refused it (the lane's failure). Where `_` doesn't
occur, the mapping changes nothing. So the change can't alter a term that
used to pass.

## 2. Soundness and correctness

The kernel checks the result, so the question is whether the carried types
are right.

- `from_to_y` is a proof of `from = y` in the `J` motive's context
  (`y`, `q: lhs = y`). For `Place::Goal`, `from = rhs`, and
  `then_of(rhs, to_lhs: rhs = lhs, q: lhs = y)` gives `rhs = y`. For
  `Target`/`Inside`, `from = lhs` and `q` itself is `lhs = y`. Both are
  correct. `to_x` read with `_ := from_to_y` gives `lhs = y`, consistent
  with `x' := y`.
- The shift `from_to_y.shift(2 + under, 2)` keeps `y`, `q` at 0, 1 and
  moves the goal's variables past `x'`, `_` and the `under` binders, which
  matches the `Var(depth + 1 - l)` reading of the other levels.
- The `proofs_carried` exclusion (2604) only leaves a proof where it is,
  which the search then visits as usual. At worst that makes an attempt
  fail; it can't make a wrongly typed term pass. It applies only to the new
  `Some(false)` attempts, so `rewrite-proof-term.sw`'s `underForall` keeps
  the old path.

Probe: the worktree's release binary accepts
`examples/accept/rewrite-under-decided-ne-if.sw` (2.0 s).

## 3. Cost

Attempts on the unfolded reading, all one after another with no nesting:
the first pass, then up to 4 decision passes (`WhereOther`/`Everywhere`
for projections, then for calls), then the proof passes, which went from
1 to 4. That is at most 9, up from 6. Each one is a full search plus round
trip with a fresh budget (`again = before`), so the failure path's worst
case grows by 1.5×. The success path is unchanged. Nothing recurses:
`replace_occurrences_as` has one caller, and the folded and as-written
readings get no proof passes.

Optional follow-up (performance only): `(WhereOther, false, Some(false))`
and `(Everywhere, false, Some(false))` are pointless when
`has_decision(cx, equation, shape, false)` is false. Carrying decisions
then finds none, so they repeat `(No, false, Some(false))`'s search. Gating
those two on `has_decision`, as `projections` already is, saves two full
searches on every failing rewrite with no decision in its goal. That
covers most `E-REWRITE-MOTIVE` failures, including those that fall back to
the as-written search. File it as a small ticket; it changes no results.

## 4. Gating

Yes. The three new tuples come after `(No, false, Some(true))`, which was
the old last attempt (1891-1896). The loop returns on the first success or
fatal error, and the error reported when all attempts fail is still the
first attempt's `e`, plus the data note. So a rewrite that succeeded at
any old attempt behaves exactly as before. The only exception is the
`check_motive` change, which section 1 covers.

## Verifier note

Programs that used to be refused can now be refused with a different
message (`E-REWRITE-MOTIVE` in place of a late kernel error), so the
verifier should include the reject examples that mention
`E-REWRITE-MOTIVE`, as well as the rewrite accept examples and the new
example's hash snapshot.

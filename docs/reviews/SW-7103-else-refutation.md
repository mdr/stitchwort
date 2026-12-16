# SW-7103 review: branch equations whose `else` reads its refutation

Reviewer: Opus (paper lane), 16 Dec 2026. Diff: `main...lane/SW-7103`
(8e89f9eeb, d02a8a719): `crates/elab/src/equations.rs`,
`equations/induct.rs`, `examples/accept/equation-else-refutation-used.sw`
and its hash snapshot.

**Verdict: merge after the one should-fix (the message format), or merge
as is and file it.** No blocking findings. Every statement generated before
is unchanged, nothing is newly refused, and the cutoff-0 shift is right at
every depth tried.

## What was checked

Binaries: main's `target/release/stitchwort` (13:47, includes SW-7098) against
the lane's (14:14, at d02a8a719). For each definition, `doc NAME FILE
--theorems 1` on both, then one `dev term FILE NAMES… --type` per binary
over all of main's equation names and `f.induct`, diffed. The script and
probes are in the review scratchpad, `r7103/cmp2.sh` and `r7103/p*/`.

| Probes | Definitions | Result |
|---|---|---|
| SW-7098's `a.sw`, `b.sw`, `c.sw`, `d.sw` | `f`, `g1`-`g8`, `c1`-`c8`, `lam`, `withLocal`, `andChain` | Every type and `induct` identical. Only `c2` (this ticket's repro) differs: 3 equations newly generated. |
| `e.sw`: reading step first (`e1`), deep after an `if` chain (`e2`), two consecutive reading steps (`e3`), reading step last, read only in the result (`e4`), the `b = False` form (`e5`), a normal `else` that doesn't read `h` (`e6`), nested in a `then` (`e7`), reads in a `then` that holds another `if k:` (`e8`), three reading steps each read by all later ones (`e9`) | 9 | `e6` identical. All others: every equation main had is identical, and every equation main refused (`E-TYPE-MISMATCH`) is now generated, 27 in all. None refused on the branch. |
| `f.sw`: `decreasing` with `h` only in the decrease proof (`r1`), `decreasing` and read in a later condition (`r2`), the same after an `if` chain (`r3`), structural recursion reading `h` (`r4`) | 4 | `r1` identical, `induct` too. `r2`-`r4`: main's equations identical, the refused ones now generated, and `f.induct` now generated (main refused it only because its case's equation was missing). |
| `g.sw`: `h` read only in a branch the earlier equations don't take (`g1`), a non-`Bool` `if h: n < 5` (`g2`), five consecutive reading steps with the last `else` reading `h5` (`g3`) | 3 | `g2` identical. `g1`: 3 new; `g3`: 6 new; none refused. |

The new statements read as intended: the hypothesis is `notH: b = False`
(or `notH: b` for the `b = False` test) and each later use of the
refutation is `(e => Bool.falseNotTrue (J (y e => y) e notH))`, e.g.
`∀ (notH: b = False) => n == Probe.needsNot b (e => …notH…) 1 → Probe.c2 b n = 1`.

Why nothing generated before can change: `reads_hyp` is `normal.is_some()
&& branch.mentions(0)`. On the equation path (unmarked), every such branch
was refused before: its later conditions, its result, or (for a mention only
in an untaken branch, `g1`) the step proofs' arguments, which
`step_proof`'s `with_tail` moves to the statement's depth with cutoff 0,
all read the statement's `b = notX` binder as a refutation. So the new
conversion and the cutoff-0 shift touch only equations that weren't made.
On the marked path (`f.induct`) the condition is the old one
(`marked && …`), and `induct.rs` never calls `steps_proof`, so the new field
is inert there. This matches the lane's "no existing hash changed".

## The de Bruijn shift (cutoff 0)

In `shared_branch`, step `i`'s `let` value is `x => call`, built at depth
`to + 1` (statement binders, `p` lets, then `x`); the next step's arguments
are at `depth + 1`, where level `depth` is step `i`'s binder. After the
remap, a reading step's branch uses level `depth` as the statement's
hypothesis `b = notX`, not as the branch's own `x: ¬(b = X)`. Shifting with
cutoff 0 by `by = to - depth` sends `Var(k)` (level `depth - k`) to `Var(k + by)`, whose level at depth
`to + 1` is `to - k - by = depth - k`: every level is preserved, including `depth`
itself, which now lands on the statement's binder rather than on `x`. Since
`to ≥ top > depth`, `by ≥ 1`, so nothing is captured by `x`.

- **Every depth of a chain**: each `let` shifts relative to its own step's
  depth, so the reading step's level means the same binder in every later
  `let` (`e2`, `e9`, `g3`).
- **Several consecutive reading steps**: each step's flag governs only its
  own `let`'s call of the next step; independent (`e3`, `e9`, `g3`).
- **Reading step last**: no next step, so the fallback `body.shift(g, by,
  1)` applies to the step's own, unremapped lambda body, where `Var(0)` is
  `x` of the original type; cutoff 1 is right there (`e4`, `g3`).
- **Marked path**: `f.induct` doesn't share tails; unaffected (above).
- **Not reading**: with `normal` none, the statement binder and `x` have the
  same type, so cutoff 1 (unchanged) is right; with `normal` some and no
  mention, the cutoff doesn't matter.

The kernel checks every one of these proofs, so a wrong index here would show
as a refused equation, never a wrong one; none was refused.

## Findings

### Blocking

None.

### Should fix

1. **The skip message differs from `induct.rs`'s for the same error.**
   `equations.rs:2987` now writes `(E-CODE: message; label)` and appends
   `"; "` even when the first label's message is empty. `induct.rs:940-948`
   already does this for `f.induct`'s kernel refusals as `(E-CODE: message:
   label)`, skipping an empty label. Use the same format and the same empty
   check (ideally one helper both call), so `doc`'s "Not generated" lines
   read alike. No test pins either message, so nothing else changes. Labels
   are bounded (`MESSAGE_LIMIT`, 240 characters a term), so length is fine.

### Nits

2. **`branch_steps`'s doc is now stale** (`equations.rs:4130-4135`): it says
   that with `marked`, "an `else` normalised by D2186 whose decrease proofs
   use the refutation gets it from the other `Bool` equation". That now
   happens on both paths, for any use. Move the clause out of the `marked`
   sentence.
3. **`Step::Dec::reads_hyp`'s doc** says "the later steps read the
   hypothesis", but the flag is any mention in the branch, its result
   included (`e4`). "The branch reads the hypothesis" is exact.
4. **Optional simplification**: the cutoff could always be 0 in
   `call_with_tail`. Where `normal` is none, the statement's binder has
   `x`'s type, so pointing at it is just as well typed, and the flag would go.
   It would change the proof terms (so hashes) of existing shared-tail
   equations; migration cost doesn't count, but it's churn for no gain in
   what's proved, so leaving it as is is fine.
5. **No test for the message change.** It's cosmetic and a kernel refusal
   is hard to provoke now. Accept without one.

## Not checked

- The lane's cost figures (40.7 M steps for a depth-100 reading chain) were
  not rerun. The quadratic growth comes from the conversion term inlined
  into every later condition. That's expected, since the statements have to
  state it.
- No tests run (paper lane). The new example's hash snapshot was read, not
  run.

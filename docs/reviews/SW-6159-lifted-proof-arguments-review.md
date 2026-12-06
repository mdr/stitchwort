# SW-6159 review: auto-found and named proof arguments lifted too

Reviewer: Opus review lane, 6 Dec 2026. Scope: `git diff main...lane/SW-6159`
(commit `86dea354c`: `lift::auto_proof_arg` replacing
`Ctx::decreasing_proof_arg`, `named_arg` calling `lift::lift_proof`, the new
example, the hash-stability test pair and the snapshots;
`docs/proposals/importer-needs.md` §3.2 "As built"). Read against the
SW-6146 review (`docs/reviews/SW-6146-lifted-proofs-review.md`, F1–F6 and R1).

## Summary

The change is small: an `auto` argument inserted by `settle_from_expected`
or `insert_with`, and any argument given by name, now go through
`lift_proof`. The gates there are unchanged. The argument must be in a
top-level computing body, its parameter type must have the proof mark, it
must not be a bare variable or an already lifted tactic, and it must not be
inside a `match` admitted early. `inline_proof` still catches proofs that
`auto` solved with a variable, and proofs that mention `%rec`, the owner or
a joined helper. So the trust and computation arguments from the SW-6146
review carry over unchanged.

I found **nothing the lane refuses that `main` accepts**, no soundness
issue, and no change to how ifs or equations are stated. Checking takes the
same time on both binaries. The findings are all low: one insertion path
the note's "every proof `auto` finds" claim misses (confirmed), redundant
nested theorems, and a test gap (the duplicate-name check doesn't cover
std).

**Verdict: merge.** N1–N3 can be filed.

## Findings

| # | Severity | Confidence | Where | What |
|---|---|---|---|---|
| N1 | low | high (reproduced) | `check.rs` `insert_until` (also `dot.rs:2586`, `defaults.rs:698`, unconfirmed) | An `auto` argument inserted on the way to a named argument isn't lifted, so "every proof `auto` finds" overclaims |
| N2 | low | high | `lift_proof` gating | An `auto` proof inside a proof that is being lifted becomes a theorem of its own (`Nat.gcd.%step.%proof2`). This is sound but redundant |
| N3 | low (test gap) | high | `hash_stability::prelude` | The "declared twice" check runs only in `examples()`. Std has no equivalent, though I found no duplicate in std by hand |

### N1: auto arguments inserted before a named argument stay inline

`insert_until` (check.rs, around line 7077) inserts the implicit and `auto`
arguments that come before a named one. It still pushes the bare metavariable
without calling `auto_proof_arg`. Probe
(`scratchpad/sw6159-review/proj/src/Probe/U1.sw`):

```
def two (a b: Nat) [auto p: b ≠ 0] [auto q: a ≠ 0]: Nat := a % b + b % a
def named (x y: Nat): Nat := two (Succ x) (Succ y) [q := Nat.succNotZero x]
def both (x y: Nat): Nat := two (Succ x) (Succ y)
```

`dev term` on the lane: `both` has `%proof1` (`Succ y ≠ 0`) and `%proof2`
(`Succ x ≠ 0`). `named` has only `%proof1`, the named `q`. The proof found
for `p` is still written inline in `named`'s own term.

This is not a regression. Main leaves it inline too, and §3.3 already
counts inline proofs as interface, which is conservative. But the note
(§3.2 "As built": "every proof `auto` finds for an `auto` parameter whose
type is a proposition") says otherwise. And whether the proof is inline
depends on whether a later argument is named, so naming `q` moves the
owner's hash when `p`'s proof changes. Two other paths that insert `auto`
arguments also skip lifting. I didn't confirm these with probes:

- the implicit and `auto` parameters before a dot call's receiver
  (`dot.rs:2586`);
- a data type's `auto` parameters (`defaults.rs:698`).

Fix (S, Sonnet): call `crate::lift::auto_proof_arg(cx, icit, meta, &dom)?`
in `insert_until`, as `insert_with` does. The fix is unconfirmed: I
didn't build it. The dot-receiver path is the same one-line change. Either
make the same change in `defaults.rs` or name it in the note as an
exception. Add `named` above to `examples/accept/lifted-proof-arguments.sw`.

### N2: nested lifting makes redundant theorems

`lifts_proofs` asks only whether the owner is a computing top-level body. It
doesn't ask whether elaboration is inside a proof. So an `auto` argument
inside a named proof is lifted as well, and the outer theorem's body calls
the inner one. In std this gives `Nat.gcd.%step.%proof2` and
`Nat.extendedGcd.%step.%proof2`: the `d ≠ 0` that `auto` finds for
`Nat.modLt a (Succ c)` inside `[decreasing := Nat.modLt a (Succ c)]`. My
probe `n1.sw` `nested` gets `%proof1` (`a % Succ c < Succ c`) and `%proof2`
(`Succ c ≠ 0`).

This is sound. Each theorem is checked by the kernel, and the outer one
refers to the inner one by interface hash. The numbering is deterministic:
both proofs start at the same position, and the sort is by
`(start, Reverse(end))`, so the outer proof gets the lower number. Both
binaries check `nested`, and `byComputing` agrees. But the inner theorem
buys nothing. The owner already sees only the outer statement, and a proof
term is never computed with, so it costs one extra declaration per nested
`auto` proof. Optional fix (S): skip `lift_proof` while elaborating a draft's
proof body, for example with a depth counter on `Ctx` set around the
named-argument `check` and the tactic bodies. File it in the backlog. It
doesn't block the merge.

### N3: no duplicate-name check for std

The assertion that no `.%` helper is declared twice is in
`hash_stability::examples()` only. `prelude()` sorts and snapshots std's lines
but asserts nothing about duplicates. I checked the lane's prelude snapshot
by hand (`awk '{print $1}' … | grep '\.%' | sort | uniq -d`) and found none. The
11 new std theorems all have distinct names:

- `Args.misuse.%proof1`
- `Array.readLt.%proof1`
- `ExitStatus.failure.%proof1`
- `ExitStatus.success.%proof1`
- `List.chunksOf.%proof1`
- `Mod.ofNat.%proof1`
- `Nat.digits.%proof1`
- `Nat.extendedGcd.%step.%proof2`
- `Nat.gcd.%step.%proof2`
- `NonEmptyList.sortBy.%proof1`
- `Text.split.%proof1`

Fix (S): move the check into `lines()`, or call it from `prelude()` and
`projects()` too.

## Checked and fine

**1. Accepting less.** I probed each shape with the lane's release binary
(built 15:09) and with main's. All probe files are in
`scratchpad/sw6159-review/`:

- `m1`: an `auto` bound in the arm of a motive-later `match`. Both check it.
- `m2`: a named plain proof holding a `match`, in that arm. Both check it.
- `m3`: R1's shape (the scrutinee's own named proof holds a `match`). Both
  give the same `E-MATCH-MOTIVE`, so this is a limit `main` already has,
  not a regression.
- `g1`: `[fits := ?]` beside a motive-later `match`, and on its own. Both
  check it under the goal, and both `audit`s list the same 6 lemmas relying
  on it (F2 doesn't come back).
- `n1`: nested lifting, an `auto` proof in a local definition, and an `auto`
  proof under a `let` and a lambda. Both check it, and three `byComputing`
  theorems agree.
- `e1`: the early-admission example (`match-not-found-admitted-early.sw`)
  with `auto` proofs added in the local definition, a `match` and the body.
  Both give the same warning and check it. The lane's names are `r.%proof1`
  to `r.%proof4`, with no duplicates. `go`'s proof stays in `go`, as for a
  local definition.
- `s1`: a named proof in a parameter's type and another in the body. Both
  check it. The signature's proof stays inline (the "a signature has no
  lifted proofs" comment holds), and the body's proof is `sig.%proof1`, so
  the signature and body numbering can't collide.

Error paths are unchanged. When `auto` fails (the first versions of `s1` and
`n1`), both binaries give the same message.

**2. Soundness and trust.** The changed code only routes more terms into
`lift_proof`, and every safeguard listed in the SW-6146 review's "Checked
and sound" still applies:

- A lifted proof is declared with `declare_def` and admitted with
  `define_group`.
- Rule F and rule I never read a proof, so computing with the lifted call
  gives the same result as before.
- The gate `mark_of_type(goal) == Proof` keeps interface dictionaries and
  `Decidable` arguments (data) out.
- An `auto` argument is a metavariable when it is drafted, so it is never
  skipped as a bare `Var`. `inline_proof` puts it back in place when `auto`
  solved it with a variable, after zonking. An `auto` that later fails
  reports its own error, the same as on main.

**3. T4.** The program's term changes only in proof arguments:

- No `%plain` was added or removed anywhere. Across all the changed
  snapshots, the only names added are `%proof`s and the new example's own
  declarations.
- In std, the only `%plain` whose hash moved is `Mod.pow.%plain`. That is a
  knock-on effect: `Mod.ofNat` and `Mod.mul` changed, and `Mod.pow` itself
  gained no proof.
- `doc`'s equation statements match `main`'s exactly for six of the
  changed `.eq` sets (`auto-conjunction`'s `modBoth`, `modBothProp`,
  `modGuard`, `modIf` and `modNested`), and for the new `firstOf`. That
  includes the plain-`if` case where the bound comes from the `if`'s
  condition (`modBoth`, `firstOf`).
- `t4.sw`, which rewrites with `firstOf.eq.ifTrue` and
  `countDown.unfold` and proves `countDown 3 = 6` by computing, checks on
  both.
- The `.eq` hashes that moved did so because the owner's hash moved, not
  because a premise changed.

**4. Numbering.** As in the SW-6146 review, proofs are numbered by where
they start, apart from the `match`es. Proofs from another batch take
numbers that later ones skip, and a proof that is inlined still takes its
number. The new `auto` drafts share their call's span. A call with two
`auto` arguments keeps push order, because the sort is stable, which is
deterministic. In the `both` probe, `p` is `%proof1` and `q` is `%proof2`.

**5. Performance.** I timed `check --no-cache` on each target with both
binaries, twice each, alternating, under `nice -n 19` with
`STITCHWORT_JOBS=2` and a load of 4 to 6. The std files are listed with
`--std`; the last three rows are example programs.

| Target | main (s) | lane (s) |
|---|---|---|
| Std `Mod/Mod.sw` | 2.47–2.48 | 2.46–2.47 |
| Std `Nat/Divides.sw` | 1.17–1.18 | 1.15 |
| Std `List/Toolkit.sw` | 0.53 | 0.52–0.53 |
| Std `Array/Stride.sw` | 2.49 | 2.42–2.43 |
| Example `auto-conjunction.sw` | 0.41–0.42 | 0.41 |
| Example `auto-readings.sw` | 2.25–2.28 | 2.21–2.23 |
| Example `int-dial.sw` | 0.58 | 0.57 |

There is no measurable slowdown, and the lane is if anything a little
faster. A caveat: these runs replay the library from its cache, so they
time the target, not a cold std load. The about 75 new theorems are all
small.

## Tests run

- The release-binary probes above, lane against `main`, one at a time.
- I ran no test suites. The lane's own `hash_stability` additions are
  covered by the verifier.

## Tickets to file

- **N1**: lift the `auto` arguments that `insert_until` inserts (and the
  dot-receiver ones), or narrow the note. Sonnet, 15 min.
- **N2**: don't lift a proof inside a proof being lifted. Sonnet, 20 min,
  backlog.
- **N3**: run the duplicate-name check over std and projects. Sonnet,
  10 min.

No decisions for Matt.

**Verdict: merge.**

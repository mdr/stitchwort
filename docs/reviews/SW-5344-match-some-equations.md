# SW-5344: L-MATCH-SOME / L-MATCHES and equations used by name

Paper lane, Opus, 17 Dec 2026. Probes run with main's release binary
(`40de88e53`) in a scratch project; no code changed.

## Summary

The ticket's premise no longer holds on today's main. Every place where
L-MATCH-SOME or L-MATCHES still fires, its fix keeps the definition's
equations (`f.eq1`, …) under the same names and with the same statements,
so a proof that uses `f.eqN` by name, in the same file or another
namespace, still checks after the fix. The cases that did drop equations
(a definition's whole-body `match`, and own arms with a `None` arm that
isn't the last) were made quiet by SW-6810 (13 Dec) and SW-7042, after
this ticket was filed (30 Nov, from SW-5336). The triage's probe kw3
does fire, but its fix keeps `kw3.eq1`: the triage assumed the fix drops
the equations without applying it.

**Recommendation:** close SW-5344 as done by SW-6810 and SW-7042, with
one small regression test (below) so a future change to the clause form
or to the lint can't bring the problem back silently. No unit-wide fact,
no check-cache change, no wording change. Nothing for Matt.

## Facts

### 1. Probe kw3 and a cross-namespace variant (project `p1`)

```
def kw3: Nat -> Option Nat          -- Probe.Kw
  | 0 => Some 1
  | 1 => Some 2
  | _ => None
theorem kw3Zero: kw3 0 = Some 1 := kw3.eq1

def kw4 …same arms…                 -- used from Probe.Use: kw4.eq2
def isZ: Nat -> Bool | 0 => True | _ => False
theorem isZZero: isZ 0 = True := isZ.eq1
```

- `lint` reports `[L-MATCH-SOME] Warning: this definition's arms only
  match: write := match some |` on `kw3` and `kw4`, and `[L-MATCHES]` on
  `isZ`.
- `lint --fix=match-some --dry-run`: `same term fixes, round 1: trying 2
  fixes … kept`, `2 fixes, 0 refused`. `--fix=matches` likewise keeps
  `isZ`'s.
- Applied for real (copy `p2`) and rechecked with `check --no-cache`: both
  namespaces check, including `kw3.eq1` in the same file and `kw4.eq2`
  from `Probe.Use`. Adding `kw3.eq2`, `kw3.eq3` and `isZ.eq2` uses shows
  the same statements before and after the fix: `kw3.eq3` is
  `5 ≠ 0 → 5 ≠ 1 → kw3 5 = None` in both, and `isZ.eq2` is
  `3 ≠ 0 → isZ 3 = False` in both. The implicit last arm of `match some`
  and `matches` gets its equation exactly as the written `_ => None` /
  `_ => False` did.

This is what docs/syntax.md ("Clause lambdas") promises: as a
definition's whole body `:= match some | p => e` is the written arms
"with the same generated equations (`f.eq1`, …) and case tree", and
`:= matches | p` likewise. The lint's own doc on `definition_alts_kind`
(crates/elab/src/lint.rs:1119) says the trailing `_ => None` shape is
"the one shape whose clause form keeps the definition's equations", and
it only fires on that shape and on `| … | _ => False`.

### 2. Other shapes (project `p4`)

- A definition with a parameter before the colon (`withP (d: Nat): Nat ->
  Option Nat`), a list pattern (`head`), and a `matches` whose middle arm
  is not `True` (`small`, `| 1 => 2 == 2`), each with a theorem using an
  `eqN`: after `--fix=match-some,matches` every theorem still checks.
- Two-argument arms (`| 0, n => Some n | _, _ => None`) don't fire.

### 3. The convertible fix on a nested `match` (projects `p5`, `p6`)

The other half of L-MATCH-SOME rewrites a nested `match x with` into
`x |> match some |`, a convertible term. Equations are generated per
top-level arm only; an arm whose body is a `match` gets none
(`E-NO-EQUATION … isn't generated`), and the lint already leaves a
definition's whole body and one equation's whole body alone. In `p6`, the
fix on `go`'s nested match left every existing equation as it was and
made `go.eq2` generated where it wasn't before: an equation can appear,
none disappears. If a later proof depends on the exact form of an arm's
body, the convertible trial already catches it: in `p5` a fix whose
dependent theorem failed was reported as `refused match-some: … (step):
fixing the convertible lints would cause an error in stepUpZero`, through
`blame_by_uses` (crates/driver/src/lint_fix.rs:987).

### 4. What guards the same-term fix today

- `lint --fix`: a same-term trial compares hashes, and an equation is a
  declaration with its own hash (`Keys.spin.eq1` in
  crates/driver/tests/projects/lint_fix.rs:1195), blamed on the fix in
  `f` through the `f.` prefix rule in `blame`. A fix that changed `f.eqN`
  would be refused, and one that broke a later declaration with no blame
  stops the run as "a bug in a lint" (lint_fix.rs:832). So `--fix` can't
  silently drop an equation.
- The editor applies same-term fixes without a trial
  (`FixClass::needs_no_trial`, "the class is one each lint's tests vouch
  for"). That is where a regression would be silent, and today no test
  vouches for the equations: `match_some_leaves_a_definitions_equations_alone`
  (crates/driver/tests/elaboration/lints.rs:191) fixes `trailing` but has
  no proof using `trailing.eqN`.

## Options considered

The brief's options, judged against the facts:

- **(a) A unit-wide fact of which `f.eqN` are used by name, to silence
  the hint.** Would need a per-declaration record of `.eqN` uses, a
  reverse-dependency edge in the check cache so a use added in another
  file re-lints `f`, and the same in the LSP's incremental state. It
  would silence a hint whose fix is harmless to those uses, so it would
  hide correct advice. Not worth building.
- **(b) Fire, and say in the note which `eqN` uses the fix would drop.**
  There is nothing to say: the fix drops none.
- **(c) Only the fix-time refusal.** Already there, for both classes
  (fact 4); it never triggers for this lint because the fix is right.
- **(d) Close, plus a regression test.** The test makes the same-term
  claim about equations one that a test vouches for, as `needs_no_trial`
  requires. Recommended.

## Work for (d)

- crates/driver/tests/elaboration/lints.rs: extend
  `match_some_leaves_a_definitions_equations_alone` (or add a sibling
  test) so the text has `theorem trailingOne: trailing 1 = Some 10 :=
  trailing.eq1` and `theorem trailingOther ∀ (n: Nat) (h: n ≠ 1):
  trailing n = None := trailing.eq2 n h`, and assert the fixed text
  checks with no errors (`checked(&path, &fixed)` with no diagnostics of
  level error). Same for a `matches` definition (`| 0 => True | _ =>
  False` with `isZ.eq2` used).
- Show it failing without the guarantee: not applicable (no bug); the
  test guards a property.
- Run only that one test:
  `task test:one -- -E 'package(stitchwort-driver) & binary(elaboration) & test(match_some_leaves)'`
  (binary name from docs/testing.md, "Features").
- Model: DeepSeek or Sonnet, XS, about 10 min agent time.
- Board: close SW-5344 with a pointer to this note; the `@[allow
  "match-some"]` on `keyword` in docs/guide/examples/proofs.sw is already
  gone (17 Dec).

## Side finding (separate ticket)

`withP` in `p4`:

```
def withP (d: Nat): Nat -> Option Nat
  | 0 => Some d
  | Succ m => Some m
  | _ => None
```

gets `W-REDUNDANT` on the last arm and also `L-MATCH-SOME`, whose fix is
always refused (`it would cause W-MATCH-TOTAL: every value matches an
arm, so this never gives None`). A hint with a fix that can never apply:
`definition_alts_kind` should stay quiet when the trailing `_ => None` is
redundant (the user's real fix is to delete that arm, after which the
definition is total and not `match some`'s). XS, Sonnet or DeepSeek,
lint.rs plus one case in lints.rs; low impact.

# Probes for SW-9021 (statements that say less than they read)

Each file is a loose probe: `stitchwort check FILE.sw` from this folder, and
`stitchwort audit FILE.sw` or `stitchwort lint FILE.sw` where the table says so.
Results are from 28 December 2026, with a compiler a few hours older than `main`.

| File | `check` | What else |
|---|---|---|
| `always-fails.sw` | checks | `audit`: both pass, "inconclusive" with `--verbose` |
| `fail-result.sw` | checks | `audit` warns: no input made the hypotheses true |
| `all-fail.sw` | checks | `audit` warns on `ageSmall`; `ageOkAlways` passes |
| `sub-nat.sw` | checks | `lint` and `audit`: nothing |
| `pattern-binds.sw` | checks | `lint`: one hint, `L-UNUSED-PATTERN`, on `atLimit` only |
| `vacuous.sw` | checks | `audit` warns on `between` and `readySorted`; the other three pass |
| `forall-hypothesis.sw` | checks | `audit` passes it; `--verbose`: "not applicable" |
| `empty-case.sw` | checks | `audit` warns on `smallOnesSmall` only |
| `int-nat.sw` | checks | nothing |
| `division.sw` | checks | `lint` and `audit`: nothing |
| `own-name.sw` | checks | `lint`: nothing |
| `own-definition.sw` | checks | `audit` passes; `audit --coverage` lists `mySortFast` as untouched |
| `cost.sw` | `lookupCheap` checks; `applyAllTime` is refused (`E-TYPE-MISMATCH`, "still waiting for `fTime`") | |
| `scripted-world.sw` | checks | `stitchwort test`: passes |
| `hidden-equality.sw` | checks | |
| `text-equality.sw` | checks | |
| `auto-bound.sw` | refused: `E-UNKNOWN-NAME`, "did you mean `maxRetries`?" | |
| `auto-bound-index.sw` | `clampBelow` checks; `memAppend` is refused (`E-UNKNOWN-NAME`) | |
| `refused.sw` | both refused: `E-ARITHMETIC` and `E-AUTO-STUCK`, each with a counterexample | |
| `good-forms.sw` | checks | `audit`: all pass, no warnings |
| `search-panic.sw` | checks | `audit` panics: `E-INTERNAL`, a bug in the counterexample search |

The files are as `stitchwort fmt` left them. The review and the guide page quote some
as first written (`(a: Nat) (b: Nat)` for `(a b: Nat)`, a `match` on its own line): the
same programs, run in both layouts.

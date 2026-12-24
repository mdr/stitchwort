# Probes for outside-a-transaction.md

Checked with batch 46's compiler and library; those of §6 with batch 47's compiler and the library of 24 December. `keepsAmong` here is the paper's `Sql.keeps`.

| File | What it shows | Result |
|---|---|---|
| `two-saves.sw.txt` | `keepsAmong` with the second property; two saves and two reads outside a transaction, true on the model and refuted | checks |
| `race-refuted.sw.txt` | the race's `finished` without its transaction doesn't keep the rule; a file of the trial's project, with the transaction taken off as in its `no-transaction.diff.txt` | checks |
| `race-same.diff.txt` | the trial's proofs, only the statement changed | checks |
| `race-loose.diff.txt` | the natural proof for `finished` without its transaction | refused, E-TYPE-MISMATCH |
| `workshop-same.diff.txt` | chapter 14's theorem, only the statement changed | checks |
| `workshop-loose.diff.txt` | `finished` without its transaction, still proved | checks |
| `workshop-whole.diff.txt` | every request one transaction | checks |
| `workshop-call.diff.txt` | a call to another service between a read and a transaction | checks |
| `workshop-failures.diff.txt` | §6: chapter 14's two theorems, only the statements changed to `Sql.keepsThroughFailures` | checks |
| `race-failures.diff.txt` | the same for the race's | checks |
| `gaps-failures.diff.txt` | the same for `examples/accept/sql-keeps.sw` and `sql-keeps-race.sw`, whose handlers have gaps | checks |
| `told-apart.sw.txt` | §6: two programs that can tell the model from a database, proved to keep every rule; run on PostgreSQL by the review's `docs/reviews/SW-8142/unread.sh.txt` in place of `unread.sw`, they answered "blotted" and "smudged" and left jobs 98 and 99 | checked; since SW-8186 the first is refused, E-TYPE-MISMATCH, with `Sql.NeedsMeaning` left to prove |
| `hand-made.sw.txt` | §6: a `Sql.Write` and a `Sql.Add` made by hand, whose meaning isn't what their SQL does (SW-8187); run on PostgreSQL 18, both saved a row | checks |

The workshop's copies leave out its settings and `main`.

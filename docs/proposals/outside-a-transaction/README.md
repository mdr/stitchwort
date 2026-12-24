# Probes for outside-a-transaction.md

Checked with batch 46's compiler and library. `keepsAmong` here is the paper's `Sql.keeps`.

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
| `may-fail.sw.txt` | §6: chapter 14's file, then a `Sql.pieces` whose pieces may also answer with a `Fail` (`faulty`, `keepsFailing`); the workshop's handlers keep the rule under it; a handler that saves after a caught `Fail` is proved not to, and one that does so inside a transaction is proved to | checks |
| `workshop-may-fail.diff.txt` | chapter 14's theorem about every request, stated with `keepsFailing` | checks |
| `race-may-fail.diff.txt` | the same for the race's | checks |

The workshop's copies leave out its settings and `main`.

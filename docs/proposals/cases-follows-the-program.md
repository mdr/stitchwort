# `cases` on a handler: follow the program before looking inside it

SW-8771, 27 December 2026. Status: a design, not decided and not built.

## The problem

A proof about a handler that looks a token up by its hash passes today only
because the hash is enormous. `Shop.Every.listedReads` of trial 15,

```text
theorem listedReads ∀ (request: Request) (after: Option Text):
    Sql.OnlyReads (() => forStaff request (listed after)) :=
  rule => cases then Sql.Steps.transaction cases
```

checked with one compiler (be09a8cfef) and batch 88's library, only the
looked-up text changing:

| Looked up by | Steps | Result |
|---|---|---|
| `Crypto.sha256Hex token.reveal`, main's definition | 50,455,029 | passes |
| the same, with `Crypto.Sha256.digest` (3daea20a32) | 121,121,667 | `E-CASES-BUDGET` |
| `token.reveal`, no hash at all | 121,092,210 | `E-CASES-BUDGET` |

Batch 87's own compiler and library give 50,367,684 and, with no hash,
121,092,322 and the same error. So SW-8771's definition does what it is for:
the hash costs nothing. The handler was always too much for `cases`.
`docs/reviews/SW-8771-no-hash-runs-out.sw.txt` shows it in one file.

What `STITCHWORT_TRACE_CASES` shows:

- **Hash written out.** Every case has over 1,000,000 nodes, so the usual
  tries stop at their first split. A case was too large, so `large_try`
  (SW-8535) is made. It splits what the program tests, whole, and goes past
  the sealed transaction. The attempt that closes the goal, under its binders
  first, takes 20 cases and 5,075,556 steps.
- **Hash small, or none.** Cases have about 130,000 nodes. The usual tries go
  on, inside the queries, and two of them take 20 million steps each. The
  tries past the seal then use up the 40 million they share, and the error's
  notes 4 and 5 say that the last tries weren't made. No case was too large,
  so `large_try` isn't made either.

No definition in the library can mend this. One that stays small leaves
`cases` with the third row of the table at best. One large enough to reach
`large_try` (over 1,000,000 nodes) is what SW-8771 is there to remove: two of
them, or one under an HMAC, pass the 2,000,000 parts of `E-RESOURCE`.

## The change

In `cases_start` (`crates/elab/src/cases.rs`), `large_try` is made when
`wants.large` is set. Two steps, each useful alone:

1. **Make it too where the other tries ran out of steps.** It has a pool of
   its own (`Pool::Large`), and a failure takes nothing from the declaration.
   It is reached only where `cases` fails today, but its callers must be
   looked at: a `cases` inside another's `then`, and a goal with an unknown.
   `listedReads` should then pass at about 125 to 150 million steps
   (estimated: today's 121 million and the 5 to 25 million of `large_try`).
2. **Make it early for a goal that waits for a sealed call**: after the first
   usual try fails, before the ones past the seal. If it fails, the others
   follow as now. `listedReads` should come to 25 to 50 million (estimated).
   Which term is found changes for some proofs, so their hashes move.

Step 2 is what meets the ticket's limit of 1.2 times batch 87's steps, or
60 million. Neither has been tried. The name `large_try` should go, as size
would no longer be the reason for it.

## Until then

`rule => Sql.Steps.transaction cases`, without the outer `cases`, passes with
the small hash, in 95,337,410 steps. SHA-256's definition can go back in (`git
revert d7533cc579`) with step 1, or before it if trial 15's proof is written
so. Tests to add with step 1: the file above as an accept example, beside
`hash-of-an-unknown-text.sw`.

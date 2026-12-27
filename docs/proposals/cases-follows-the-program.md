# `cases` on a handler: follow the program before looking inside it

SW-8771, 27 December 2026. Status: step 1 is built
(`crates/elab/src/cases_followed.rs`). Step 2 is a design, not decided.

## The problem

A proof about a handler that looks a token up by its hash passed only because
the hash is enormous. `Shop.Every.listedReads` of trial 15,

```text
theorem listedReads ∀ (request: Request) (after: Option Text):
    Sql.OnlyReads (() => forStaff request (listed after)) :=
  rule => cases then Sql.Steps.transaction cases
```

checked with one compiler (be09a8cfef) and batch 88's library, only the
looked-up text changing:

| Looked up by | Steps | Result |
|---|---|---|
| `Crypto.sha256Hex token.reveal`, the hash as eight words | 50,455,029 | passed |
| the same, with `Crypto.Sha256.digest` (3daea20a32) | 121,121,667 | `E-CASES-BUDGET` |
| `token.reveal`, no hash at all | 121,092,210 | `E-CASES-BUDGET` |

What `STITCHWORT_TRACE_CASES` shows:

- **Hash written out.** Every case has over 1,000,000 nodes, so the usual
  tries stop at their first split. A case was too large, so `large_try`
  (SW-8535) is made. It splits what the program tests, whole. The attempt that
  closes the goal, under its binders first, takes 20 cases and 5,075,556 steps.
- **Hash small, or none.** Cases have about 130,000 nodes. The usual tries go
  on, inside the queries, and two of them take 20 million steps each. The
  tries past the seal then use up the 40 million they share. No case was too
  large, so `large_try` isn't made.

No definition in the library could mend this: one that stays small leaves
`cases` with the third row of the table, and one large enough to reach
`large_try` is what SW-8771 is there to remove.

## Step 1: a last check, once the declaration has failed

Making `large_try` wherever a `cases` ran out would have been wrong. What is
around a `cases` goes by its failure: `t` in another's `then` is tried in each
case, and a body has its retries. A proof accepted today after such a failure
could then get another term. So the try is made where nothing goes by the
failure any more: in a body's second check, after the declaration has failed
with every retry it has, and only if each of its errors is `E-CASES-BUDGET`.
In that check a `cases` that ran out makes the program-following tries alone.
It has a quarter of the steps that the first check took, or 5 million.

## Step 2: following the program early

A handler that needs this pays for the failure first. If the
program-following try came after the first usual try that fails, for a goal
that waits for a sealed call, `listedReads` should take 25 to 50 million steps
(estimated: one usual try's 20 million, the 5 million of the try that closes
it, and up to 20 million for the one before that, which ran out in the trace).
Step 1 leaves it at 134 million.

It would need:

- a place in `sealed_tries`, before the ones past the seal, with a pool of
  its own, so that one that fails takes nothing from what follows it;
- a look at each caller that goes by a `cases`' failure, which step 1 avoids:
  another's `then`, tactics that try one proof after another, and lints that
  try a proof with a part left out;
- all the hashes recorded again. Proofs that a later try finds today would be
  found by this one, with other splits. No statement changes.

Whether it pays depends on how many handlers get to step 1: `STITCHWORT_RETRY_METRICS`
counts them, as `cases_followed`.

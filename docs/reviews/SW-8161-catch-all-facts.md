# Review: `arithmetic` uses what a catch-all arm knows (SW-8161)

An independent review of `b820098e5d` and `1e0e4b01ea` (merged as `d316d02c31`), on batch 52,
24 December 2026. **Verdict: merge, with the fix below, which is on this branch.** The kernel is
unchanged and checks every proof, so what could go wrong is a refusal, a crash, or slowness.

## What it does

After `| 10 => …`, the variable of a catch-all arm carries a mark saying it isn't 10. When the
search has failed, `linear_once` adds `n ≠ k` for each mark on each `Nat` atom, as a fact with two
cases, and searches once more, within 4,000 rows. A proof is made (`literal_facts::prove`) only for
the facts the certificate splits on.

## Fitting it to SW-8211

`NTerm` is now a flat list of parts, so `NTerm::V(i)` and `NTerm::Lit(k)` became `NTerm::var(i)` and
`NTerm::lit(k)`. That is one line. No recursion comes back: a mark is only on a variable by itself,
so a fact is always one variable and one number. The recursion test passes with no new entry.

## Found and fixed: `rewrite repeatedly` rewrote more than before

`rewrite repeatedly` skips a rule whose premise isn't proved. With the arms' facts more premises
were proved, so more rules fired, and a goal that a hypothesis had closed was no longer closed: this
checked with batch 51's compiler and was refused (`E-REWRITE-REPEATEDLY`, "what is left: `8 + 5 =
20`"):

    match n with
      | 0 => Inl byComputing
      | _ =>
        let closed := known byDecision            -- f n + 5 = 20
        Inr (rewrite repeatedly [conditional, plain])   -- conditional: 1 ≤ k → f k = 8

A premise of a `rewrite` rule is now proved without these facts (`prove_rule_premise`), as before
the change. `examples/accept/rewrite-repeatedly-catch-all.sw` is the test. A plain `rewrite` could
use the facts safely where it now stops with `E-REWRITE-PREMISE`; that is an improvement for later.

Also changed, as a precaution: inside `cases … then arithmetic` a failure means "go on splitting",
so the facts now wait for its last tries, as the search with free chains does. I found no program
that needed this; it is to keep the proofs that `cases` finds by splitting.

## What I checked

- **The facts are true in their arm.** An arm with a condition rules nothing out; the plain arm
  beside it still does. With two values matched, `| 0, 0 => … | x, y =>` doesn't give `x ≠ 0`, and
  `| 0, _` does. In a nested match that binds `n` again, each `n` has its own facts and the message
  shows the right one. `Some n`, `Succ k`, an earlier catch-all in another column, `Int` of both
  signs, and numbers of 22 digits work.
- **Undoing.** `literal_facts::proves` only reads. The proofs are made after the last search, just
  before `emit`; an attempt undone later takes its drafts with it (`Snapshot`). Conjunctions,
  redundant listed facts, `byFacts`, `cases` and `auto` inside a nested match all check.
- **A body checked twice.** Several proofs drafted at one place, in a body that is checked again
  because a `match` in it must compute first, check in every shape I tried. A `match` admitted early is
  found again by its place alone, so I expected trouble here and found none; I didn't trace why.
- **Other callers.** An `auto` argument of a `rewrite` rule isn't affected: the rule fired without
  its proof before too. In `byFacts` a success is always a whole proof.
- **Messages.** A failure shows the ordinary message; its facts may include `n ≠ 10 (the arms
  above)`, and then the model agrees with them.

## Cost

User time of one `check --no-cache`, an arithmetic goal in the last arm, batch 51's compiler
against this one (one run each, on a busy machine):

| Program | Batch 51 | This branch |
|---|---|---|
| 60 arms, `60 ≤ n` | refused, 1.61 s | proved, 1.69 s |
| 60 arms, false goal | 1.61 s | 1.57 s |
| 60 arms, goal needing no arm | 1.67 s | 1.66 s |
| 300 arms, false goal | 1.60 s | 1.59 s |
| two nested matches of 60 arms, false goal | 1.60 s | 1.65 s |

Most of each figure is loading the library.

## Limits, not faults

- `arithmetic` proves `60 ≤ n` after 60 arms, and gives up at 100 (a chain is at most 64 cases).
  The message is then the ordinary one, with a model such as `n = 0` that an arm rules out, and
  nothing says the arms' facts were left out.
- `auto` manages 3 arms and not 4: its smaller limits allow two nested splits. `arithmetic` written
  out proves the same goal. `docs/syntax.md` doesn't say so.
- `| _ => gcd b (a % b)` still needs its proof: `arithmetic` knows nothing of `a % b` for a
  variable `b`.

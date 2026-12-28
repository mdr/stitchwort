# Splitting on what a call did: `match reify`

Part of the [proving guide](../proving-guide.md).

- **`match reify (() => helper args) with`** splits on what a call did, not
  on how the helper decides it. Use it when the goal runs a helper whose
  row is closed (`{Throw Refusal}`, `{Fail}`, `{State Nat, Fail}`) inside
  something larger, under whatever handlers, and `cases` wanders into the
  helper's body (the characters of a text it tests, the `match` its
  `let … else` became). One clause for finishing and one for each
  operation of the row, written as a handler's; in each, every such call
  in the goal, and in the hypotheses, is what it did, and the rest
  computes, so `cases` or `byComputing` finishes the clause:

  ```
  theorem refusedVisitsDontCount ∀ (count: Nat) (token: Option Text) (refusal: Refusal)
      (refused: (visit count token).snd = Err refusal):
      (visit count token).fst = count :=
    match reify (() => caller token) with
      | return name => cases
      | Throw.raise thrown, _ => byComputing
  ```

  (`docs/guide/examples/proofs.sw`, `reify-helper`, checked with the
  guide; three theorems about a service this way are in
  `docs/proposals/proving-through-handlers/`.) Nothing is proved about the
  helper first and the helper isn't changed: its row is the fact. For a
  helper that can only stop (`{Throw e}`, `{Fail}`) the law
  `Throw.isItsResult t: t () = Result.orThrow (Throw.toResult t)`
  (`Fail.isItsResult` likewise) says the same as an equation, so `rewrite
  Throw.isItsResult (() => caller token)` turns the call into its result
  and a `match` on `Throw.toResult (() => caller token)` splits it; use
  `match reify` when a hypothesis mentions the call too, or rewrite the
  hypothesis as well (`rewrite … at h then`); the `match` on the result
  then refines `h` in each alternative, named among the scrutinees or
  not. **It splits on the first operation only.** That is
  everything for a helper that can only stop. A helper that is answered
  and goes on (it reads the state, then decides) needs the handler's
  sequencing law, as `State.runThen` is for `State.run`; and an open row
  (`{Fail | e}`) is refused, `E-REIFY`.

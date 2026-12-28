# Walking a parser: `byWalking`

Part of the [proving guide](../proving-guide.md).

- **`byWalking [lemmas] then t`** writes the `givesThen`/`givesDone`/`givesWeaken`
  chain for a statement about a parser, following its code: a lemma per call,
  a `match` where the code splits, the post at each value (docs/syntax.md,
  `byWalking`). Use it where the hand chain would only restate the code: one
  lemma per call, the same leaf proof at every value (give it as `then t`,
  naming the walk's binders: `first`, `firstFacts`, `nextValueFacts`).
  Register a function's lemma with `@[walk]` where every walk should use it.
  The walk reads the continuation off the code, so it needs no
  `[j := …]`-style lemma (`readsAtAfterLeft`): it binds with the family's
  own bind lemma (`readsAtThen`). An operation performed directly
  (`Parse.mark()`, or `Parse.mark().left + 1` as a fuel) is a call like any
  other: std's mark lemmas (`Parse.givesMark`, `readsMark`,
  `readsAtMarkHere`, `followsMark`) are `@[walk]`, and a lemma about an
  operation can be registered too. A call whose arguments make it compute
  at once (`blockLines (Succ here.left) …`, `downFrom 5 3`) still takes
  its function's lemma.
  A `byWalking` inside a `match` of its own (a `match more with` in the
  proof, whatever its depth) starts from a goal whose code the match has
  already stepped, so a call shows as the operation it performs
  (`Parse.next …`, not `look()`): the `@[walk]` lemma about the function
  still fits it, and the theorem's own recursive call is found from its
  statement (`examples/accept/walk-nested-match.sw`).
  Where two leaves need different proofs, run
  `stitchwort check --expand-walk` and edit the chain it writes (or add
  `--stdout` to print it, leaving the file alone); keep the
  walk only where it is shorter than the chain.
  A two-run statement (`Parse.Follows`) is walked in lockstep: the walk
  needs no `followsThenEq`, since it rewrites values the lemma says are
  equal itself, and a lemma's premise about a function the call passes on
  (`endsFollow` for `tupleEnds inner`) is walked or taken from the
  brackets. It stops where the two runs' code differs in shape. It can't
  line up two runs whose calls get values that are related but not equal,
  such as `Parse.mark()`'s alike marks feeding a fuel (`followsListItems`,
  `followsAtomAfter`): keep those by hand.
  A call nested in an argument (`let y := f (g ())`, `size (look()) + 1`)
  needs no lemma for the nesting: the walk reads it as `let x := g ();
  let y := f x`, writing `givesThen (givesThen … (x xFacts => …)) (y
  yFacts => yFacts)`; only `Parse.ReadsAt`, whose bind lemma has a fact
  about the mark too, still stops there.
  Where a call's lemma doesn't fit as it is and the walk weakens it, the
  error is the weakening's; `STITCHWORT_WALK_TRACE=1` prints the direct
  fit's own error on standard error ("direct fit failed: …"), with the goal.

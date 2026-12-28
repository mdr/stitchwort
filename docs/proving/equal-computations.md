# Proving two effectful computations equal

Part of the [proving guide](../proving-guide.md).

**When you need it.** You wrote a faster parser (`Parse.pickBy`, which
searches the values' words without building `(word, value)` pairs on every
call) and want it to be the old one (`Parse.pick`) so that every lemma proved
about the old one carries over. State `pickBy … = pick …` once
(`Parse.pickByIsPick`, `Parse/ReadsChars.sw`), then `rewrite` with it in
`readsPickBy`, `runsPickBy` and the rest (`Parse/RunsChars.sw`). An equation
between computations is a statement about `Effect.Comp` values, so it is
proved by comparing them operation by operation.

**The recipe.**

1. **See why `byComputing` alone fails.** Both sides are a call to an
   operation (`Parse.literal`) with a continuation, but the continuations
   differ: one searches the values, the other their pairs, so the sides
   first differ at `values.head` against `(word values.head, values.head)`.
   `byComputing` on the statement is `E-REFL` ("`byComputing` can't prove
   this"), and its Note 2 shows where they differ.
2. **Peel the call.** `Eq.cong (Effect.Comp.Call _)` makes the goal that the
   two continuations are equal, and `Quot.funext _ _ _ _` turns that into a
   goal for each answer the operation can give (`match | True => … | False
   => …`). A branch where both sides compute to the same thing is
   `byComputing`.
3. **Prove the loop as its own lemma.** The search recurses over the list, so
   state the part after the first operation as a theorem about a general
   `next` (`Parse.thenPairsIsWords`, by induction on the list: the same
   `Eq.cong`/`Quot.funext` step, then the lemma itself on the tail).
4. **Name each continuation.** What follows the search (`found => match found
   with …`) must be a `def` of its own, one per side (`Parse.pickFound`,
   `Parse.pickByFound`), so the proof can write it as the function
   argument of `Quot.funext`. A `…Paired` wrapper (`Parse.pickFoundPaired`)
   is the one side expressed in the other's terms.
5. **Finish with the bind.** `Eq.cong [x := …] [y := …] (Effect.bind _)` then
   `Quot.funext _ _ x y (match | None => … | Some found => byComputing)`
   compares the two continuations case by case.

The worked proof, as in std (`Parse.pickByIsPick`):

```
theorem Parse.pickByIsPick ∀ (values: NonEmptyList a) (word: a → Text):
    Parse.pickBy values word = Parse.pick (values.map (value => (word value, value))) :=
  Eq.cong
    (Effect.Comp.Call _)
    (Quot.funext _ _ _ _ (match
      | True => byComputing
      | False =>
        (Eq.trans
          (Parse.thenPairsIsWords values.tail word (Parse.pickFound values word))
          (Eq.cong
            [x := Parse.pickFoundPaired values word]
            [y := Parse.pickByFound values word]
            (Effect.bind _)
            (Quot.funext _ _ (Parse.pickFoundPaired values word) (Parse.pickByFound values word) (match
              | None => rewrite List.mapMap values.tail Pair.fst (value => (word value, value))
              | Some found => byComputing)))).flipped))
```

**Pitfalls.** Each was reproduced on a scratch file with the release
binary (20 Dec 2026, SW-7411), by breaking the proof above.

- **Writing a continuation inline.** `[x := (found => match found with |
  Some v => v | None => Empty.absurd Parse.stop())]`, or
  `Quot.funext _ _ (found => Parse.pickFoundPaired values word found) …`,
  is `E-ABILITY`: "this may perform `Parse`, which isn't allowed here", at
  the `Parse.…` call inside the lambda. A continuation is effectful, so it
  can't be written in a theorem; name it as a `def` (step 4) and apply the
  `def`.
- **Leaving the function arguments of `Quot.funext` as `_`.** The `None`
  arm then fails with `E-REFL` (`byComputing` can't prove this) between the
  real goal and `_y None`: the unknown function was never solved. Pass the
  two named `def`s. (Here `[x := …]`/`[y := …]` on `Effect.bind` could be left
  out and the proof still checked, so write them only if the checker asks.)
- **`byComputing` or `rewrite` in an arm that needs the other side's
  shape.** These fail loudly, not silently: `byComputing` in the `None` arm
  is `E-REFL` showing the two `Literals` lists after computing
  (`[…, ..(values.tail.map …).map Pair.fst]` against `[…, ..values.tail.map word]`),
  and `rewrite List.mapMap …` in the `Some` arm, where the goal already
  holds, is `E-REWRITE-NOTHING` ("found no … in the goal", with the note
  that `byComputing` proves it). Read the printed goal, then use the one that
  fits the arm. When the sides contain a `match` written inside a std
  function (`Parse.pick`), the error adds a note that the compiler turned it
  into a function source can't name, and what to do: give it a `def`.
- **Anything effectful in a theorem body**, e.g. a bare `Parse.mark()` as the
  proof: `E-ABILITY`, as above, with the note to add `Parse` to a function's
  type. A theorem has no ability row; talk about the computation through a
  `def` that runs it (`Parse.thenPairs`, `Parse.pickFound`).

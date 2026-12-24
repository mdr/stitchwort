# The row a loop is given, and laws that must fit it

SW-8287 and SW-8268, 24 December 2026. Statements marked *(run)* were
checked with a build; the others come from reading.

## The problem

```
def cleared (ids: List Nat): {Sql Shop, Fail, Throw Text} Nat :=
  ids.foldLeft 0 (gone id =>
    match Fail.toResult (() => (Jobs.table.delete .id (Sql.is id)).save) with
      | Ok (Ok _) => gone + 1
      | Ok (Err _) => Throw.throw "a job could not be removed"
      | Err _ => gone)
```

`Sql.Steps.foldLeft` didn't fit this loop. With the turn moved to a
definition of its own it did, so a proof was shaping the program.

**Where the order comes from.** A written row is sorted: `{Fail, Throw,
Sql}`. A loop's row argument starts as an unknown and takes abilities in
the order the turn performs them: `{Sql, Throw, Fail}`. The loop is then
wrapped in one `Effect.translate` into the written row, and that move stops
at a loop over an unknown list, so no law about `foldLeft` matches.

**Why SW-7986 didn't mend it** *(run)*. It checks such a body a second time
with each row given its abilities sorted (`rows_in_order`). Here two rows
are out of order: the loop's, and the row argument `e` of `Fail.toResult`,
whose thunk has the row `{Fail | e}`. That `e` takes the whole row around
it, `Fail` included. Given that at the start, `{Fail | e}` names `Fail`
twice, the second check ends in `E-DUPLICATE`, and the first check's terms
are kept, the loop's row with them.

## A. The cures

**1. Don't seed a row that repeats an ability (built).** The second check
gives no order to a row argument that holds an ability its own call's type
names. The loop still gets its sorted row, and `e` takes its order from
the row around it, which is now the sorted one.

- *Moves:* the terms and hashes of bodies whose second check failed this
  way. In `counted` (a loop like the one above) the only change to the
  outside of the term is that the `translate` round the loop is gone
  *(run)*.
- *Refused:* no body by itself, since the first check still stands when the
  second fails. A later proof that spells out the old order of a term that
  moved could stop fitting, as with SW-7986. None did in the files run.
- *Compiled code:* the same loop with one signature map fewer. Native code
  and the reference evaluator print the same, before and after *(run)*.

**2. Use the row around the loop where the loop's is a reordering of it.**
Whether it is one is known only when the turn has been checked, so this is
the second check again. Giving the loop the row around it from the start
would be simpler, but a loop that only reads would then be typed as able to
fail and throw.

**3. Keep every row sorted as it grows.** An operation already checked
carries its position in the row, so inserting an ability before it means
making those positions unknowns, solved when the row closes (option B of
[row-tail-order.md](row-tail-order.md)). It needs no second check, and it
moves about the same terms. But it changes how every operation in an open
row is built, and a row whose shape isn't known yet reaches the unifier,
which can fail where today's doesn't. There is no first check to fall back
on. The loop's compiled code would be as in 1.

**4. Let a move compute through a sequence or a loop.**

- *Through a sequence* the equation is a theorem: `translate m (bind c k) =
  bind (translate m c) (x => translate m (k x))`. *(run: about
  20 lines)* Its proof uses function extensionality, so the two sides are
  not equal by computing.
  As a conversion rule it would be a new rule in the kernel, with a paper
  and a kernel review. Every term with a stuck move could read back
  differently, and its hash could move.
- *Through a loop* no conversion rule serves: `foldLeft` is an ordinary
  definition, and so is a loop a program writes for itself. It takes one law
  for each loop function, applied by hand or by a tactic.
- Neither needs to change the compiled code, since the kernel's conversion
  isn't part of what the compiler turns into code.

**What cure 1 leaves.** A loop *inside* a handler, `Fail.toResult (() =>
ids.foldLeft …)`, in a function that may itself fail *(run)*. Its row holds
`Fail` twice, so it can't be read, nor sorted, and the move round the loop
stays. It kept its first check before too. Two
smaller cases also keep the first check: nested handlers (`served` in the
guide's desk) and two of SW-8055's probes in `q4.sw.txt`.

**Beside SW-8055 (D4213).** That branch takes the handled ability out of `e`
itself, and refuses four forms that check today, which is what D4213 asks
about. Neither cure replaces the other *(run, with an early build of that
branch)*:

| | cure 1 | SW-8055 |
| --- | --- | --- |
| a handler in a loop's turn, the program above | mended | not |
| a handler in a route (`row-order-handled-ability.sw`) | mended | mended |
| a loop inside a handler | not | mended |
| forms refused that check today | none | four |

## B. One law for `Sql.Steps` and `Sql.StepsWithClock`

A law stated over `{Sql db | e}` meets a program in `{Sql db, Fail, Throw
r}` through a move, because `Sql` can be resumed and so sorts after `Fail`
and `Throw`. So every law is written out for each closed row.

- **Cures 1, 2 and 3 don't help.** They put rows in the written order, and
  in that order `Sql` is never the first.
- **Cure 4 helps in part.** It would carry a law past one move, but the move
  also stands between the program and the handler that gives `steps` its
  meaning, so each law would need the handler's own law for moves as well.

**What would do it: laws over a bare row.** `{e} a` meets any row with no
move. The judgement then can't name `Sql`; it takes a *reading* instead,
which says for each operation of the row what must hold of its answers, and
which respects implication. With that, `bind` and `foldLeft` are proved once, by induction on the
computation and the list, for every row *(run, in a copy of the library)*.

*Not shown.* A reading of `Sql` itself: my attempt didn't check. A row can't
be written as a type's argument (D4186, closed), so the reading for
`{Sql db, Fail, Throw r}` has to be found from the program's type, and I
haven't shown how. Nor have I shown that a goal still computes to
`now way kept => …`, which is what makes the proofs short.

*What would go from `Steps.sw`* (1,033 lines), if that works: the
`Sql.StepsWithClock` forms of `bindFrom`, `bind` and the ten loop laws,
about 215 lines. `transaction`, `handled` and `keeps` stay in both, since
they say what a handler does with the clock.

## Recommendation

- **SW-8287: cure 1, built here.** It is small, it keeps the first check to
  fall back on, and the program above is proved as written
  (`examples/accept/sql-keeps-loop.sw`).
- **D4213 stays open**, for the loop inside a handler. The route it was
  first about no longer needs it.
- **SW-8268: a probe first**, of a reading for `Sql` found from a program's
  type. If the goals stay as short as now, move the loop laws to it;
  otherwise keep the two copies, which cost lines and nothing else.
- **Cure 4: leave it**, as [row-order-control-first.md](row-order-control-first.md)
  says of its general rule, until a proof needs it that neither of these
  serves.

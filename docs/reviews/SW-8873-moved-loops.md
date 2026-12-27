# A loop over a named function doesn't fit the laws about loops (SW-8873)

*27 December 2026. What is measured is marked; the rest is judged from the code.*

## The problem

A handler that only reads and answers `Http.ok (rows.map .view)`, where `view` may fail (`{Fail}`),
can't be proved to only read. With `rows.map (room => room.view)` this proves it **[measured]**:

    theorem listedReads: Sql.OnlyReads (() => listed) :=
      rule => cases then Sql.Steps.mapThen (room => cases) (views => cases)

`rule => cases` alone proves neither form **[measured]**: `cases` doesn't go round a list. Nothing
below changes that.

## The cause

The two are different terms, in a program of `{Sql Office, Fail, Throw ApiError}`:

- `rows.map .view` is `translate m (List.map [{Fail}] view rows)`: `.view` is made the function
  `Room.view` itself (D506), so its row decides the loop's, and the finished loop is moved.
  `rows.map Room.view` is the same term, and so is a `forEach` (`examples/reject/law-for-a-loop-over-a-name.sw`).
- `rows.map (room => room.view)` is `List.map [{Sql Office, Fail, Throw ApiError}]
  (room => translate m (view room)) rows`: the lambda's row is left open, and each call is moved.

`Sql.Steps.map` is about the second. For a list that isn't known the two are equal by induction and not
by computing, so neither the unifier nor the law's statement is at fault. The hint L-METHOD-SECTION
called them the same; since this ticket it, and L-COMPOSE, are quiet where the row around the lambda
has more in it than the functions perform.

## A, not taken: elaborate the name as its lambda

Where the row around is larger, `.view` and `Room.view` would become the lambda. All three forms would
fit the laws, but proofs accepted today would be refused. With `small: {Fail}` holding the loop
`rows.map .seen`, and `whole` calling it from the larger row, both of these check today **[measured]**:

    theorem sectionIsWhole: bySection = whole := byComputing
    theorem nameIsWhole: byName = whole := byComputing

A proof carried over from `{Fail}`, which the compiler's own note advises, is at risk in the same way.
The terms and hashes of such programs would move too.

## B, proposed: move the goal by a proved equation

Five equations, each for any two rows that have abilities, and any `m` between them:

    translate m (xs.map f)                = xs.map (x => translate m (f x))
    translate m (xs.forEach f)            = xs.forEach (x => translate m (f x))
    translate m (xs.filterMap f)          = xs.filterMap (x => translate m (f x))
    translate m (xs.flatMap f)            = xs.flatMap (x => translate m (f x))
    translate m (xs.foldLeft initial f)   = xs.foldLeft initial (y x => translate m (f y x))

All five are proved as library code, 4 to 7 lines of proof each, from `Effect.translateBind` and
`Effect.bindCong` **[measured]**: [SW-8873-moved-loops.sw.txt](SW-8873-moved-loops.sw.txt), checked as
`Effect/Moved.sw` in a copy of the library. The rows are written `Effects.Ops op res`, so the empty row
and a bare row variable `{e}` aren't covered; a pure function isn't moved in this way.

**How the compiler finds them.** By a mark that only the library may use (`@[moved]`, say), on an
equation whose left side is `translate m (F … f …)`. No name of a function is in the compiler, and a loop
added to the library later gets the mark with its equation.

**When.** Only after a law, or the law in `cases then law`, has failed against a goal with a moved loop.
`fallback_notes` (crates/elab/src/check/compare.rs) sees the failed call and the goal, and
`with_moved_note` (messages.rs) already recognises "moved on one side only". The retry must come before
the error is made, in `fallback_with_holes` or beside it. It rewrites the goal with the equation, tries the
law once more, and carries the proof back with the equation. A proof that passes never gets there.

**What it could get wrong.**

- The failure may surface in an argument. In `rule => Sql.Steps.map (room => cases)` the error reported
  today is the inner `cases` on `_f room`, not the mismatch **[measured]**. So the retry has to compare the
  law's conclusion with the goal first, before the arguments.
- A failure is information elsewhere: a retry, an `Or`'s sides, hints that drop an item. A proof found
  where one failed can change what is chosen, so every caller of the fallback is to be looked at.
- The goal may hold several moved loops, or one under two moves. Take the outermost, once; no search.
- The second try must have steps of its own: running out is fatal.
- The proof term holds the equation, which uses `Quot.sound`, as `Effect.translateBind` does.
- The goal has the loop under the program's `() => …`. The rewrite needs the motive that abstracts the
  moved loop alone, and `m` must be the same term in both places.

**Estimate.** The equations and the mark 20 minutes, the retry 60 to 90, tests and a review of the callers
40: about two and a half hours of an Opus lane. First a pilot: write the rewrite by hand in the proof of
`listed`, and see that the law then fits.

## C, not taken: a second law for each loop

`Sql.Steps.mapMoved` and its like, about a moved loop. Small, and in the library alone, but one more name
to learn for each loop and kind of handler, and `.view` still isn't the same to the law.

## Since then: the message (SW-8886)

`rule => Sql.Steps.map (room => cases)` now reports the law, with the note about the moved loop, and not
the inner `cases` on `_f room`. The note was looked for already, by comparing the law's conclusion with the
goal, but `Sql.Stepping.Steps _failing _rule (…)` computes to nothing while `_failing` is unknown, so the
two had no part in common. The unknowns that fit the goal are now worked out for that comparison alone
(`moved_apart`, crates/elab/src/check/apply.rs), and undone after it. The same step is what B above needs
to compare the conclusion before the arguments.

`rule => cases then Sql.Steps.mapThen (room => cases) (views => cases)` still shows the inner `cases`:
`mapThen` proves something of `next (xs.map f)` with `next` unknown, which doesn't say where in the goal the
loop is.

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

## B, built: move the goal by a proved equation

Five equations, each for any two rows that have abilities, and any `m` between them:

    translate m (xs.map f)                = xs.map (x => translate m (f x))
    translate m (xs.forEach f)            = xs.forEach (x => translate m (f x))
    translate m (xs.filterMap f)          = xs.filterMap (x => translate m (f x))
    translate m (xs.flatMap f)            = xs.flatMap (x => translate m (f x))
    translate m (xs.foldLeft initial f)   = xs.foldLeft initial (y x => translate m (f y x))

They are the library's, `Effect.translateMap` and so on in `Effect/Moved.sw`, 3 to 7 lines of proof each,
from `Effect.translateBind` and `Effect.bindCong`. The rows are written `Effects.Ops op res`, so the empty
row and a bare row variable `{e}` aren't covered; a pure function isn't moved in this way.

**How the compiler finds them.** By a mark that only the library may use, `@[loop.moved]` (a provisional
name), on an equation whose left side is `translate m (F … f …)`. No function's name is in the compiler, and
a loop added to the library later gets the mark with its equation. An equation is used where its file is one
that the module needs, so that a proof doesn't depend on what else is loaded: `Sql/Steps.sw`, which has the
laws about loops, imports them.

**When.** Only once the declaration has failed for good, in the second check that `crates/elab/src/further.rs`
makes of it. The first check only notes that a law failed against a goal waiting for a moved loop. This is
what settles "a failure is information elsewhere": whatever reads a failure in the first check, reads the
same as before, so everything accepted before is accepted with the same term, and a proof found in the new
way that a later step refuses can only be that of a declaration which was refused anyway.

**What is done** (`crates/elab/src/moved_loop.rs`). The goal is followed to what it waits for, through the
functions that run the program, to a `translate` of a loop with an equation. The goal is rewritten by it, as
`rewrite Effect.translateMap then law` would, and the law is tried once more. A loop moved twice is done
again inside that try, a move at a time. Only for propositions. The try has steps of its own, and running
out of them isn't an error.

**If that fails too**, the error is the law's own, at the same place. It no longer says to write the
lambda, which wouldn't help, but marks what failed once the loop was moved (`note one` for `note job`), or
says that the try took too many steps.

**Measured** (27 December 2026, evaluation steps of the whole declaration, one run each):

| Proof | with the lambda | by name, before (refused) | by name, now |
|---|---|---|---|
| `Sql.Steps.map (room => cases)` | 0.5 M | 1.6 M | 5.7 M |
| `Sql.Steps.filterMap`, `flatMap`, `foldLeft` | 0.3 to 0.4 M | 1.6 M | 5.0 to 5.3 M |
| a loop in a loop | 0.6 M | 9.8 M | 12.1 M |
| `Sql.WorkerSteps.forEach` over a function that writes | 0.3 M | 31.7 M | 37.1 M |
| `cases then Sql.Steps.mapThen …` | 1.1 M, 0.1 s | 161.6 M, 13.6 s | 149.4 M, 13.4 s |

So a proof by name passes, but costs what the refusal cost: the first check has to fail first. That is
little for a law by itself. After `cases then` it is 13 s, since `cases` goes on splitting where its `then`
fails, for as long as it is allowed. Trying the moved loop there at once would save that, and would change
the terms of proofs that pass today by a later split.

## C, not taken: a second law for each loop

`Sql.Steps.mapMoved` and its like, about a moved loop. Small, and in the library alone, but one more name
to learn for each loop and kind of handler, and `.view` still isn't the same to the law.

## Since then: the message (SW-8886)

`rule => Sql.Steps.map (room => cases)` now reports the law, with the note about the moved loop, and not
the inner `cases` on `_f room`. The note was looked for already, by comparing the law's conclusion with the
goal, but `Sql.Stepping.Steps _failing _rule (…)` computes to nothing while `_failing` is unknown, so the
two had no part in common. The unknowns that fit the goal are now worked out for that comparison alone
(`moved_apart`, crates/elab/src/check/apply.rs), and undone after it.

Where the proof is `rule => cases then Sql.Steps.mapThen (room => …) (views => …)` and what is given for an
item doesn't prove it, the error is still the inner `cases`: `mapThen` proves something of `next (xs.map f)`
with `next` unknown, which doesn't say where in the goal the loop is.

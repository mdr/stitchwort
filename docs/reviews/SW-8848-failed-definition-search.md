# When may an error about a failed definition end the search? (SW-8848, SW-8849)

The design, since built as section 22 of
[error-retry-cost.md](../proposals/error-retry-cost.md) says, which is what holds where they differ. The programs are in
[SW-8848-probes](SW-8848-probes), run with the compiler of `fbdd3e613c`.

## What happens

`Short` fails, and stands in as an assumption of its statement, so
definitions that use it check. A proof then takes a value of type `Short …`
apart with a pattern. `Short` can't be unfolded to its `∃`, so the pattern
fails with an ordinary E-TYPE-MISMATCH (for a record pattern,
E-CANNOT-INFER). Nothing marks that error, so every retry around it is made.
"Needs `Short`" is worked out from the messages after the last one
(`blame_failed_dependency`). `reproduction` and `like-receivedNeeded` show
this.

## The simple rule is wrong

Ending the search at an error that mentions a failed definition refuses right
theorems. Two are pinned in `examples/reject/right-beside-a-failed-definition.sw`:
`anotherWay`, and `takenApart`, where the error is at a pattern. In both the
first way solves a type parameter from the goal, and `settle_body`'s second
way solves it from the arguments.

## The narrower rule

Mark the error certain (`Diagnostic::with_certain`) where

1. a pattern that names a constructor, a tuple or a record's fields takes a
   value apart, and
2. the value is a call, a field or a plain variable whose type is **written**:
   the head is a declaration with its signature, a parameter with a written
   type, or a `let` of such a value, and
3. the result type of that signature, with **every parameter left abstract**,
   computes to a call of a failed definition: its stand-in
   (`Elaborator::is_error_stand_in`, by the definition's number), or, where it
   has none, one whose state is `State::Failed`. An open goal's assumption is
   not one.

The third condition does the work. It asks what the signature says, not what
the type turned out to be, so nothing solved during the check goes into the
answer. `undo::fatal` heeds a certain error at every retry, so no retry has to
be taught anything. The marks of `unavoidable.rs` would not do: only the
choice between plain code and a run heeds them, and they count the variables
and solutions that the *type* rests on, so an error about something bound
inside a `match` or lambda is avoidable at everything around it.

What each way could change:

| Way | Can it change the type of the value? |
|---|---|
| `settle_body`, `variables_body`, `lambda_late`, `propagate_failed` | Yes, where the head comes from an unknown: `takenApart`, and `byParameter` and `byLet` in `signature-or-parameter`, are right the second way. Condition 3 excludes them, since `idl x: a` has the parameter `a` at its head. Where the signature itself says it (`written`, same file) an unknown can only change the arguments of `Short`. |
| `propositions_body` | It settles literals and dictionaries earlier. Those are arguments of the head too. |
| `pure_first`, and the second check | They choose between a value and a computation that gives it. A signature's result is the same type under a row or without. A lambda's untyped parameter, or a `let` of a call that can't be judged, may differ; the first isn't written, and for the second the signature is still what is asked. |
| `match_named`, `unfold_path` | They change how the goal is shown or unfolded, not a value's written type. A `match` can refine a hypothesis's type; one whose head shows only then (`May o xs`, `inArm` in `field-annotation-match`) isn't covered, since its signature is stuck on `o`. |

**Not proved:** that every way elaborates the pattern at all. I found no form
that tries one written expression and then another, and the rule for names
(SW-8667) rests on the same assumption, but I read for it and did not
search exhaustively. An implementation needs the shadow compiler of SW-8780
before it can be trusted.

## Does it end `receivedNeeded`'s search?

**By the trace and by reading, yes; it hasn't been run.** The orchestrator's
trace of the real project (`STITCHWORT_RETRY_METRICS=trace`, still running when
this was written) has `receivedNeeded` fail first at Needed.sw:198, and all 15
retries logged for it by then follow this one error:

    E-TYPE-MISMATCH: these patterns match a `Pair`, but the argument has type `?`

The `?` is not an unknown type. The printer writes `?` for a call of any
assumption (`is_assumed` in `pretty.rs`), and a stand-in is one; an unsolved
unknown has its number or a name after it (`?12`). `matched` in `field-annotation-match` gives the
same words, for a value whose type is written as `Short xs x`. In the trial the
value is `needed row there open waits`, and `needed` is a `let` of a call of
`neededStill`, whose signature ends in `Needed after`. That unfolds to
`… → Short after row.product` whatever the arguments are, so all three
conditions hold. (The `?` in a message is a fault of its own: it hides the one
name the reader needs.)

## For comparison: a smaller allowance of steps

It loses right theorems in the same way, only more rarely. `anotherWay` takes
5,930 steps in all, so nearly any allowance lets it through. In
`costly-second-way` the same theorem has one more argument, proved by
computing, and takes 68,930; the 3,000 in it can be any number, so for each
allowance there is a right theorem that is reported. It would also make what is
reported depend on a count of steps, which moves with the compiler. What it has
over the rule is that it needs no argument about types and also covers failures
that aren't at a pattern. It could be harmless only if running out said
"not checked, as `Short` has an error" and that counted as neither accepted nor
wrong.

## SW-8849: when is a missing field certain?

**Only where the receiver's type is written, by the same test as above:** its
signature, with every parameter abstract, computes to a data type, and that
type has no such member (`lacks_member` in `dot.rs`). The members in scope are
the same in every way, so the type is all that can differ. A member that a
`match` generates isn't covered.

- `missing-field-written`: `house.onHand` with `(house: House)` written is
  wrong whatever is tried. `noticedKeeps` in trial 17 is this case.
- `missing-field-other-way`: in `lambdaFirst`, `x => x.stock` is first checked
  with `x` as `Other`, which has no `stock`; the second way makes `x` a `House`,
  and the theorem is accepted. So "the type is worked out" is not enough.

"The same in every way" is no test that can be made while the first way runs;
"written" is. A receiver such as `(idl house).onHand` is just as wrong but stays
unmarked, since `idl`'s signature says only `a`.

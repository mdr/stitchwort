# Errors no retry rescues (SW-8074)

24 Dec 2026. A note before building: which errors inside a `let <-` block
can stop the retries around them, and whether remembering failures would do
better.

## The cost

Each `let p <- e` line is an application, `e.map (p => rest)`, around the
rest of the block. When anything inside fails, three ways are tried at each
line:

| Way | What it changes |
|---|---|
| P, the first | the application's result type is unified with the expected type before its arguments are checked (`propagate`) |
| N, `propagate_failed` | no propagation, here or in any application inside (`no_propagation`); the call is inferred, then compared |
| R, `pure_first`'s run | the expression is elaborated as a computation in the empty row, by the effects elaborator, with P and N again inside |

So a mistake `d` lines deep is elaborated about 3^d times, and the whole
body is run again once for each round of local helpers admitted
(`local_retries`). Measured on the big parser (`item`, the SW-7996 fixture
with one more nested `match`), on the SW-8043 build:

| Program | Steps | Retries |
|---|---|---|
| correct | 8,912,068 | 0 |
| unknown name after the inner `match` | 61,682,996 | 48 `pure_first`, 18 `propagate_failed`, 2 `local_retries` |
| a triple pattern for a pair, same place | 61,729,918 | the same |

Both now report the right error; they take seven passes' worth of steps to
do it.

## Can P's failure be rescued by N or R? By kind

A retry rescues an error only if its way can elaborate the same source
without meeting it. N and R change what an expression is checked
*against* (an expected type with unknowns in place of a known one; a row),
and the order arguments are checked in. They change no binder and no
scope.

| Error | Depends on | Rescuable by N or R? |
|---|---|---|
| Unknown bare name (`afterr`, `mkEntry`) | scope only: "a local variable, the file's own declaration, an import by name, a name from an `import N (..)`, or the default" (`docs/syntax.md`) | No, with one condition, below |
| Unknown field or dot function (`weight.size`) | the receiver's type | Yes in principle: a receiver whose type holds an unknown (a literal, an unsolved implicit) can come out as another type under N |
| Missing or unknown record field | the record type, which a literal takes from its expected type | Yes in principle: that is exactly what N changes |
| Named argument that the function doesn't have | the function's type | As unknown field |
| Constructor pattern with the wrong number of fields | the constructor, found by name | No where one constructor has that name; yes where the scrutinee's type picks among several |
| Tuple pattern against a type that isn't a pair | the scrutinee's type | Yes in principle |
| Type mismatch | everything | Yes, often: it is what the retries are for |
| An ability a pure context can't perform | the row | Already skipped: `pure_first` returns `Kind::Ability` at once (SW-439) |

**Evidence.** I traced every retry over thirteen library namespaces and
413 accepted examples, a third of them (`STITCHWORT_RETRY_METRICS=trace`,
each fire paired with its outcome). `pure_first` and `propagate_failed`
rescued 54 times: 48 after a type mismatch and 6 after `E-CASES`. They
fired 3 times after a record-field error and never rescued it; they never
fired after an unknown name, an unknown field or a pattern error. That is what
the table predicts, but a sample of accepted code can't show a rescue is
impossible, only that nothing here relies on one.

**The counterexample for unknown names.** I looked for a name bound in one
way and not another and found none: a handler's continuation, a `match`'s
named scrutinee and a pattern `let`'s variables are all written in the
source, and no name is resolved by its expected type. The real
counterexample is not about scope. It is a construct that tries
alternatives and reports one alternative's error: if `first` fails on an
unknown name and `second` on a mismatch, and the name's error is the one
passed up, then under N `second` may pass and the whole is rescued.
Closers, `auto`'s hints and `cases … then` are such constructs. So the
rule must be structural: the unknown name stops a retry only where every
node of the source between the name and the retried expression is an
ordinary former (application, lambda, block line, tuple, record literal,
`if`, `match` arm, pipe, field), each of which succeeds only if all its
parts do. A `match` arm that one way finds unreachable is safe in this
direction: N and R know less than P, so they reach at least the arms P
reached.

## The alternative: remember that the rest failed

Remember, within one elaboration of a block, that the rest failed at a
place with a kind, and don't elaborate it again from the outer lines. It
would bound every kind of error: each line would cost its own three ways
plus one pass of the rest, quadratic in depth at worst where it is now
exponential.

It is not sound as stated. The outer line's N and R exist to change what
the inner lines are checked against, and that is how they rescue: before
SW-8043 a `let p <- match` block passed only because the outer N let the
inner `match` be inferred, after the inner line had failed at the same
place with the same kind under P. A memo keyed on place and kind would
have refused every such block. Keyed on the whole context (the ways in
force, the expected type, the types of the variables in scope, and the
checks put aside to wait) it would be sound, but that is a memo of the
elaborator's inputs, and the waiting checks make "same inputs" hard to
state. It is a design of its own, not a small build.

## Recommendation

1. **Build the structural rule for unknown bare names.** Mark the error
   where it is made (a detail flag beside `certain`, set only for a name
   that resolves to nothing: not `X has no y`, not a field). `pure_first`,
   `propagate_failed`, and the other expression-level sites (`lambda_late`,
   `by_variables`, `after_arguments`, `held_*`, `match_apart`) return it at
   once when the path from the retried expression down to the name is all
   ordinary formers. The whole-body sites stay as they are. Expected: the
   unknown name on the big parser falls from 61.7 million steps to about
   one pass for each whole-body run, under 30 million; a `slow_failures`
   limit holds it.
2. **Add the constructor-arity rule only if it falls out of the same
   mark** (one constructor of that name in scope). Otherwise leave it.
3. **Don't build a rule for the wrong pattern, record fields or unknown
   fields.** Each depends on a type that N can change, and I can't argue
   that it never does. The triple-for-a-pair case stays at 61.7 million
   steps: slow, but it finishes with the right message.
4. **Two follow-ups, each a paper first.**
   - The context-keyed memo above, which is what would bound mismatches.
     Before designing it, profile the wrong-pattern case to see how much
     of each retry is elaborating the receiver `match` again, which
     succeeds every time: reusing successes may be simpler than
     remembering failures.
   - `local_retries` runs the whole body again after each round of
     admitted helpers: a threefold multiplier on both measured failures.
     It rescued 42 times in the sample, so it earns its place; whether a
     round can be skipped when what was admitted can't matter to the
     failing expression needs its own argument.

## Open questions for the orchestrator

- Is the whitelist of ordinary formers the right boundary, or should the
  alternative-trying constructs be listed instead? The whitelist fails
  safe: a former left off only costs speed.
- Should the whole-body sites also stop on a marked unknown name? I left
  them, since I haven't read what `local_retries` admits closely enough to
  say it can never bring a name into scope.

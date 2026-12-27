# Making a note only for an error that is reported (SW-8866)

**Not needed, so not built.** Asked was how to make a law's note only for an error that is reported, since fmt spent 59.5 M steps in
1,490 searches for 3 notes, all in proofs that are accepted. The search itself was made cheap instead: 7.8 M in 1,480, with the same
3 notes [measured by the coordinator]. `sibling_law.rs` now asks two things before it tries anything:

- Is there a law that proves the wanted kind of thing? Only then is the proof elaborated again to see what it says. This order alone
  wasn't enough: 46.72 to 46.71 M in `Syntax.FollowsDeclData`, the dearest namespace, since it had such a law.
- Can the law's conclusion be what is wanted (`ruled_out`)? That law, `Parse.followsLoop`, took 34 M there in 199 failed tries. It
  proves a `Parse.Follows` of a `List`, and one of a `Pair` was wanted. A law is left out if both are calls of one definition and
  give two different data types for a parameter that the definition's body has whatever it is, as in `value: a`. With it, 0.7 M.

The design, from reading the code at `a1754a0677`: `check/sibling_law.rs` tries other laws where an
argument doesn't fit: up to 8 for one form of the argument, 3 M steps each and about 24 M in all for one note. It does so at the
error, so also in a way of checking that a later way gets past.

## What exists

| | What it knows or keeps | Use here |
|---|---|---|
| `only_tested` | the caller throws the error away | leaves the search out already |
| `known_arms::failure_undone` | two places that always try again (`match_named`, `unfold_path`) | the same. The other retries decide after the failure, by its kind or by what was left, so they can't say so beforehand |
| `undo::LeftForRetries`, `known_arms::uncounted` | what a search must take back | keeps a search from changing the check; puts nothing off |
| `goals::GoalSnapshot`, `enter_snapshot` | a goal's context as terms, to enter again later | the nearest to keeping the context. It gives up where an unknown is left |
| `checked_further` | its end is not the last: other ways follow, and it may report the first check's error or the second's | too early |
| `cases_followed` (SW-8771) | checks a body once more when "the declaration has failed for good" | **the place, and the pattern**: it puts the start back, sets a limit, and reports the first errors if it fails too |

`left_out`, `near` and `written_argument` all search at the error, inside a snapshot. None puts anything off.

## Keep the context, or check once more

| | Keep what the search needs | Check once more, with the note on |
|---|---|---|
| Accepted declaration | for every such error: its context and expected type read back as terms, which can be large | a number and a flag for each such error; no search |
| Refused declaration | one search | one search, and the check again up to that error |
| Same note? | often not: these types have unknowns, which are dropped when the way is undone, and may name helpers that are dropped too. The note must also be put where today's stands, below those added after it | yes, if the check gets to the same error in the same state |
| Same error again? | not needed | expected, not certain: the check is the same from the same start, but what the evaluator remembers changes the steps, and so what runs out |

## Recommendation

**Check once more, but only as far as the error.** Where `with_sibling_law` would search, it only numbers the place, and the error
carries its numbers (an enclosing call may ask again about the same error, so there can be several). When the declaration has
failed for good, after `cases_followed`, and a reported error has a number, the body is checked again from its start. The
error is known again by its number and its place, not by its code or message. There the search is made; after the last number the
check stops, and only the note is taken from it. An error from the first way costs part of one pass, not all the ways again; one from a late way costs up to
everything before it. The limit is the steps taken when the error was numbered, plus the search's own. If the error doesn't come
up again, there is no note: a loss of help, never of an accepted program.

**What must not change:** the notes given today, word for word and in their place among the others, and which error is reported.
Three things need care:

- `has_method_note` also keeps `dot.rs` from adding its own note to the same error further out. If a law is found, that note goes.
- An error shown while checking still goes on (`progress.rs`) will lack the note until the report.
- Tests, defaults, `partial` bodies and `decreasing` steps don't pass `cases_followed`. They keep today's search until they have
  such a place too.

A shadow compiler can check it: search at the error as today and at the report as proposed, and log every reported error where the
two differ. **Build it only if the numbers show that searches in accepted declarations are a real part of the rise.** If the cost
is mostly in refused ones, this saves only the searches for errors nobody sees, and pays for a part of the check again.

## Other notes that would gain

- `near.rs`: the same way, though it also changes the errors of other arms and drops a warning.
- `dot.rs`'s `other_method_note`: the same way; it searches little.
- `left_out.rs` and `written_argument.rs`: not as they are. They put another error in place of the first, at another place or with
  another message, and the retries may go by that. `left_out` doesn't ask `failure_undone` today, which the others with a search do.

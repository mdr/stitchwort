# The mend of the `_` in a named `match` (SW-8364)

State on 25 Dec 2026, for whoever takes this up again. The hole itself is c9e29acbe7; the mend is 7dc07b22f9, both on `lane/SW-8363`. It answers the review (`docs/reviews/SW-8364-hole.md`, on `lane/SW-8363-review`), whose finding and program numbers are used here. The work was put off, so **the mend compiles and passes clippy, and nothing else has been run on it.** That it settles the findings below is from reading the code.

## What it does

A `_` is solved from the goal only if nothing put aside may still settle it. `Since::settled_later` (`matching/near.rs`) decides that, and any doubt counts as "may": then the `match` waits, as it did before the hole existed. It says yes where:

- an unknown of the scrutinee was made before it, has a fallback, or stands for a proof;
- any comparison of ability rows is put aside, wherever it came from, or anything awaits a lifted `match`;
- a row unknown made since is still open;
- a `rewrite` rule is being read (`decl.hole_log` is `Some`);
- a check, an instance or a proof of the scrutinee still waits, or a motive or draft was added since;
- the scrutinee solved an unknown older than itself.

`Later` (`state/attempt.rs`) lists what is put aside. It takes `Mark` apart field by field, so a new list in `Mark` doesn't compile until someone decides whether it belongs.

A goal over the step limit now gets its own error, "the goal is too large to look for this in". Before, it was silently left alone.

## The review's findings

| Finding | Answered? |
|---|---|
| 1, a row comparison put aside (67, 70, 71) | Meant to be; not run |
| 2, a `_` in a `rewrite` rule (73, 74, 76) | Meant to be: no hole is solved in a rule at all; not run |
| 3, another term accepted (72) | Perhaps, if its cause is finding 1's, which nobody has traced. Only a hash snapshot can show it |
| 4, a search that stops at 64 calls takes the one it found (98b) | **No.** `unfold_path::opened` must say that it stopped, and that must count as having given up |
| 5, `auto` arguments, comparisons, the solved `_` in a warning | No |

`Search::fit` still compares how many things are put aside before and after, which the review warns about. For rows and lifted `match`es the count is zero there, or the hole would have been left alone. For the other lists that isn't argued.

## Before it is merged

1. Run 67, 70 to 74 and 76 on it. Six of them (all but 67) are the example `match-hole-settled-later.sw` on `lane/SW-8363-note`. Its hash snapshot must not move: that is the test for finding 3.
2. Mend finding 4, with 98b as a reject example.
3. Try `s1` and `s2` of the review's `second-check` programs, for the second check of `byFacts` (SW-8340).
4. Run the hole's own examples again: they last passed on c9e29acbe7.
5. Merge the note's branch first. Both change `matching/near.rs`, and the note's search has changed there since (`Search::changed`, `Search::chains`).

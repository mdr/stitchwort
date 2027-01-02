# Values for a type that holds a proof about its fields (SW-9325)

**Status:** the rule below is built, 2 January 2027. It needs no syntax and no mark from
users, and it changes only which values the counterexample search tries.

## The problem

The search makes the fields of `{ code: Text, known: code == "EUR" || code == "GBP" }`
blindly and then asks whether `known` holds. A type that few values fit gets none, so a
false theorem about it has no counterexample. Three tickets mended a case of this each:
SW-9027 (an equation that doesn't compute), SW-9293 (a proof field that an instance
decides) and SW-9324 (texts written in the program are tried).

## What proof fields say

Counted from the text of every `.sw` file in the repository, by part of a conjunction or
disjunction, in types that aren't propositions themselves. The counts are of a pattern
search over the source, so they are close, not exact.

| Shape | Count | Blindly made values |
|---|---|---|
| a field against a number (`n < 10`, `200 ≤ code ∧ code ≤ 599`) | 173 | enough near 0, none for a range that starts above about 40 |
| for every value (`∀ key => …`) | 154 | none: nothing decides it |
| an equation with a computation (`height = rows.length`) | 73 | few, by luck |
| one field against another (`low ≤ high`) | 70 | enough |
| a comparison with a computation (`2 ≤ letters.length`) | 53 | enough if small |
| a field is another field or a constructor | 36 | few, by luck |
| a named check (`isCode code = True`) | 34 | depends on the check |
| a length or size | 16 | enough if small |
| a remainder (`side % 2 = 1`) | 11 | enough |
| every element, sorted, distinct | 9 | enough while short |
| a field against a text or a character | 6 | only texts the program names |
| membership | 4 | as above |

## The rule

**Run the proof field on unknown fields, and where it can't go on, give a value to the
unknown that it waits for.** (Haskell's Lazy SmallCheck and the "needed narrowing" of
functional logic languages do this.)

No shape is looked for. `code == "EUR"` waits first for whether `code` has a character,
then for which one, and the number it is compared with is what to try. A `List.length`, a
membership, a sortedness check or a check that the program defines is the same walk
through whatever it computes by.

1. Each data field starts as an unknown. The proof fields are what is to hold.
2. A proof field that computes to true is dropped; one that computes to false ends this
   attempt. An equation between an unknown and a value gives the unknown that value, and
   one between two constructors becomes equations between their fields.
3. Else what it waits for is found as `cases` finds it, and the unknown there is taken
   apart: a data type into each constructor with new unknowns (whose own proof fields
   join what is to hold), a number or a character into the numbers that the stuck
   computation still mentions, with the numbers beside each, and small ones. Where several
   proof fields wait, what a value is made of comes before the numbers and characters in
   it, so a text has its length before its characters.
4. The likeliest choice of each unknown comes first. An attempt costs four for each choice
   passed over on the way to it, and one for each time a list grows; the cheapest is next,
   and of equal ones those whose earliest choice differs, so that what is found varies.
5. What is found is a *pattern*: a value with holes for the parts that no proof field asked
   about, and for each number that larger ones fit as well (`2000 ≤ weight` gives any
   number from 2000). It is used like one more constructor: listed by size with values for
   its holes, and drawn.

Values made this way pass the type's proof fields by the same test as any other, so a wrong
guess costs steps and can't show a false counterexample.

**Only where few fit.** The patterns are worked out only for a type with fewer than eight
values among the first 300 made blindly (or as many as 60,000 steps make). Others keep
exactly the values they have, in the same order, so no counterexample found today moves.
For a type with patterns their values are listed after those made blindly, and the steps
for making it blindly are limited, which used to take all there were.

**Steps.** The search's limits are as before. Working out the patterns of a type takes at
most about 300,000 of the 2,000,000 steps that listing inputs has, and trying out the
numbers as many again.

## The statement too (SW-9376)

The same walk runs over a statement, its hypotheses to hold and its conclusion not to, with
its parameters as the unknowns. It is for what the inputs made without looking at the
statement don't meet: a text that a parser accepts, five days from 5 up, an entry with two
currencies.

- **When.** After the listed and the random inputs, where none of them is a counterexample
  and they aren't all there are. So what was found before is found the same, and as small.
- **What it takes.** At most a fifth of the search's steps (2,000,000 of 10,000,000), from
  what the others left: the limit for the whole search is as it was. Not in an audit, where
  every theorem is proved.
- **Hypotheses first.** The conclusion is taken apart only once no hypothesis waits: they
  say what its parameters are. An equation `f text = Ok number` gives `number`, as it does
  for the inputs made blindly.
- **Texts.** A text may also begin with one that the program's own definitions write, as a
  parser that reads a word and then compares it asks for its characters one by one. A
  character is tried as the ones it is compared with, then as others that the computation
  names, then as a letter, a digit and a blank; where one test reads character after
  character (a run of digits), those it has had least come first.
- **What is shown** was run as a whole on the reference evaluator, as for any other input,
  and is then shrunk.

Measured on statements written for the purpose about four programs, 26 false and 13 true
(ledger, rota, sheet, roguelike), as on a failing proof: the blind search finds 12 of the
false ones, and this 8 more, each in under 1,600,000 steps. Of the six left, five need a
longer text than the steps allow (a line with a date, say) and one is too large to be
searched at all. A true statement takes up to the 2,000,000 more.

## What stays out

- **For every value** (`∀`): nothing decides such a field, so no value can be tested either.
  This is the largest shape left; it needs values made by the type's own functions
  (SW-1063, undecided).
- **Arithmetic to be solved** (`3 * n + 1 = 100`): the numbers mentioned are tried, with
  those beside them, and no equation is solved.
- **Large values**: a pattern is the smallest way to meet the field. Long sorted or
  distinct lists are as rare at random as they were.
- **Recursive types with a proof field at each node**: as today.
- **Fields read only through a hash or a map built from an unknown list**: they wait for
  the list, which is tried small.

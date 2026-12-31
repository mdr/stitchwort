# Trial 19: a ledger, by a newcomer

> The program is in [SW-9283-ledger](SW-9283-ledger), the small programs behind the findings in [SW-9283-probes](SW-9283-probes).

Thursday 31 December 2026, 12:32 to 14:26, on compiler `a55f382b93`. I knew the guide (chapters 1 to 11), `docs/syntax.md`, `doc`, `search`, `--help` and the compiler's messages, and nothing else until the program was done. Checks ran with two jobs on a Mac that was also building other things (load about 10). Figures are measured unless a line says *judgement*.

## Verdict

Yes, I would use it for this. The program was right within minutes: four checks to a working version, exact money, ten kinds of mistake told with file, line and column in one run. Four of the five proofs took about four minutes together, and the change to several currencies took under three. The fifth, that what `print` writes reads back, took about 40 minutes and twice the lines of the whole program.

What would make me hesitate:

1. **A small slip in a proof can cost a minute or more of silence.** One unknown lemma name inside nested calls took 93 s to be refused; a three-line program shows it (finding 1). Four times a check took between 77 and 110 s where the usual one takes 5 to 15 s, not always for this reason (findings 3 and 6).
2. **Proofs about a parser are long.** 994 of the 1,389 lines of proof are for (e).
3. **What isn't stated isn't seen.** The date range has no theorem, and no proof noticed when I broke it. A test did.

## Times

The clock includes thinking and writing. The compiler wasn't there until about 13:07; I read the guide for five minutes of that, wrote the first draft in four, and waited for the rest.

| Step | Clock | Minutes | Checks |
|---|---|---|---|
| Reading the guide, first draft | 12:32-12:37, 13:00-13:04 | 9 | 0 |
| The program working, all commands tried | 13:04-13:08 | 4 | 4 |
| Tests (18) | 13:08-13:09 | 1 | 2 |
| Proofs (a), (b), (c) | 13:08-13:11 | 3 | 8 |
| Proof (d) | 13:11-13:12 | 1 | 8 |
| Proof (e), first go: every word reads back | 13:12-13:36 | 24 | about 25 |
| Four breaks | 13:38-13:39 | 2 | 4, and 4 test runs |
| Currencies: program, proofs, 4 more tests | 13:40-13:42 | 3 | about 8 |
| 50,000 entries, three ways | 13:42-13:44 | 2 | 0 |
| Proof (e), second go: rows, then the whole file | 13:44-14:15 | 31, of which 13 lost to a search (see friction) | about 22 |
| Breaks again on the final program | 14:16-14:20 | 4 | 5, and 5 test runs |

(e) went over the 25 minutes of a step at its first go, because two failing proofs took 78 s and 110 s to check and hid what was wrong. I left it, did the rest, and came back.

## Size

| Part | Lines |
|---|---|
| Program (model, reader, reports, printing, command line) | 481 |
| Tests (22) | 128 |
| Proofs (a), (b), (c) | 311 |
| Proof (d) | 84 |
| Proof (e) | 994 |

A check of the finished project from nothing (library cached) takes 25 s on one job. `audit` passes all 118 theorems.

## What the theorems promise, and what they don't

- **(a)** `everyEntryBalances`: every entry in the books of any files sums to zero in every currency. It is true because an `Entry` holds the proof, so an unbalanced one can't be made. `leftOutBalances` says the stronger thing: whatever the lines, an entry with one amount left out balances once it is filled in.
- **(b)** `balancesSumToZero`: the last line of `balance` is zero, for any entries and currency. It is the sum of the top accounts, as the report prints it.
- **(c)** `parentIsSum`: an account's balance is what was posted to it plus the balances of its children.
- **(d)** `registerEndsAtBalance`: the last running total of `register` is what `balance` says.
- **(e)** `printedBooksRead`: reading the lines that `print` writes for the books of any files gives the same accounts and entries, with no mistake.

They don't say:

- anything about `--from` and `--to`, the order or layout of the reports, or the text and place of a mistake: those have only tests;
- that a file which should be accepted is. A reader that refused everything would satisfy (a) to (d); (e) rules that out only for files in the form that `print` writes;
- for (e), that joining the lines into a file and splitting it again gives the lines back. The theorem starts from the list of lines. A test covers that step on an example.

(e) forced two changes of the program. The parser of a line became six small functions, which reads better. `declared` became a set of accounts, not of paths, which is also better. The proof didn't make either one worse.

## The breaks

| Break | Proofs | Tests | The message |
|---|---|---|---|
| The left-out amount with the wrong sign | `leftOutBalances`, and since (e) `entryFinishes` | 8 of 22 | Before currencies: "this statement is false; a counterexample", with the drafts. Now only an "integer model", which says nothing to a tired reader |
| `<` for `<=` at `--from` | **none** | 1 | The test's name, "both ends of a period are kept" |
| A top account left out of the roll-up | 4, `upwardsByChild` first | 3 | Very good: path `[""]`, amount 1, left 0, right 1 |
| The left-out amount taken twice | as for the sign | 8 of 22 | As for the sign |
| (extra) `print` forgets the currency | `rowOfPosting` | 1 | Very good: "these make two `Amount`s that differ in `currency`" |

With the sign wrong, or the amount taken twice, the program refused good entries rather than print wrong balances: the check that makes the proof in `Entry` ran and failed.

## The change to several currencies

Under three minutes. It touched 101 lines of the program and 28 of the tests. In the proofs of (a) to (d) it touched 214 lines, mostly for the one thing that really changed: a left-out line now stands for one posting in each currency of the entry. The proofs of (b), (c) and (d) gained a parameter and nothing else, since they were about a list of postings and not about where it came from. The errors after the change to `Posting` were a complete list of what to do.

## 50,000 entries

A made-up file of 5.6 MB. `check`, `balance`, `print`, `register` and `balance` with a range gave the same output, byte for byte, from the native program, `run` and `run --js`; a separate small script agreed with all 28 balances. `balance` took about 2 s native, 3 s with `run` and 7 s as JavaScript, start-up included, in 390, 630 and 870 MB. Usable in all three; the memory is a lot for 5.6 MB.

## Findings

Heaviest first. None is a wrong answer or a crash.

**1. One unknown name in a nested call makes the check five to six times slower a level.** [unknown-name-nested.sw](SW-9283-probes/unknown-name-nested.sw):

```
theorem three ∀ (n: Nat): n = n := use _ (use _ (use _ (List.nosuch _).left))
```

0.1 s with no `use`, then 0.4 s, 2.4 s and 12.5 s. It needs a name looked up in a namespace, an argument and a field after it: `nosuch _` alone, or `List.nosuch _` without `.left`, is quick. The 12.5 s are only 54,069 steps, so the step limit doesn't stop it; *judgement*: the time goes on looking for names to suggest, once per try. In the ledger it was 93 s. SW-8704 and SW-8725 mended other shapes of this; I found no ticket for this one.

**2. A correct proof is refused, because `_` is taken to be the tail of the list.** [hole-solved-as-tail.sw](SW-9283-probes/hole-solved-as-tail.sw): for a goal about `[x, ..rest].filter p`, `List.sumByFilter _ (+ 1) (> 3)` is read as being about `rest`, and the error is a type mismatch. With `[x, ..rest]` written out it is accepted. I met it in a `calc` step and in a `rewrite`, and it took reading both sides of the message to see that `_` was at fault.

**3. A right proof about a parser gets much dearer with each step.** [parser-steps.sw](SW-9283-probes/parser-steps.sw): a chain of `Parse.runsOnThen` over one, two and three pairs of steps takes 0.01 s, 0.24 s and 1.6 s (0.15, 3.3 and 21.6 million steps). This is why the parser had to be cut into small functions.

**4. `_` isn't found where the list of a fact is a range.** [hole-in-a-range.sw](SW-9283-probes/hole-in-a-range.sw): given a proof of `(0 ..< 5).all (< 9)`, `List.allMember _ _ small` says "expected `_xs.all _p`, but this has type `(0 ..< 5).all (<= 8)`". The two visibly fit. Giving both by hand works.

**5. "Aren't equal", with the same text on both sides.** [same-sides.sw](SW-9283-probes/same-sides.sw): `(a ++ b) ++ c` against `a ++ (b ++ c)` behind a date's text. The note prints both sides as the same line and doesn't say where they differ; without the date it does say so.

**6. Two proofs that I couldn't make small.** `rewrite <- shape, same then filled` in `dateIsWord` took 78 s (400 million steps); split into two lemmas it takes 5 s. `finished` in [Books.sw](SW-9283-ledger/src/Ledger/Proofs/Books.sw) takes 8 s, over a third of the whole check, to split four conditions. Several `rewrite`s near an `Entry` ended in "a value was too large to write out"; the same step stated as a lemma about variables was immediate. That advice is in the warning W-REWRITE-UNCONFIRMED and not in the error.

**7. The counterexample was lost with the currencies.** The same break of the same theorem was shown with an example before the change and without one after it. *Judgement*: the search can't make a `Currency`, which now holds a proof about its text.

**8. Missing in the library**, each short and generic: `Parse.RunsOn` lemmas for `mark`, `peek` and `takeWhile` (there are ones for the rest of the family); splitting what was joined gives the parts back; that the digits of `Nat.toText` are digits; the lines of joined lines. `Args` has no subcommands, so `ledger register ACCOUNT FILE` is matched by hand and `--help` can't describe it.

**9. Small things.**

- `.impossible` on an equation says to "give it a name and prove the goal by `cases`". That is right for a bare `cases`; I wrote `cases h`, which is refused with no way on ([impossible.sw](SW-9283-probes/impossible.sw)). Say "`cases` on its own", or let `cases h` do it.
- `search` prints theorems with `(x ∈ xs)` among the parameters, and a theorem written that way is E-PARSE: "a parameter needs a type".
- `if small: ∀ (x ∈ xs) => x < 10 then` has no way to be decided; the note doesn't mention `xs.all (< 10)`.
- `(_ == path)` as a function gives a type mismatch with no word of `(== path)`.
- A definition's equations are `eq1` to `eq5` in one place and `eq.ok`, `eq.within.ok`, `eq.ifFalse.ifTrue` in another. I guessed wrong five times; the errors named the right ones each time.
- For `xs.length > 1` as a condition, the equation's premise shows as `(x => 1 < x) (…)`.
- `cases [keep key]` on something it can't split suggests `match same: [keep key] with`, brackets and all, which is a list.

**Is it known?** I looked on the board after the program was done. Finding 1 is a new shape of SW-8704, SW-8725 and SW-8816; 5 is close to SW-8045 and SW-8545, both done; 6 is close to SW-8937 and SW-9273. I found nothing for the others, by searching titles only.

## What went well

- **The messages.** Most errors showed what was found and expected, where the two first differ, and often the exact fix. "This statement is false; a counterexample" saved the most time.
- **Holes.** I sketched the whole of (e) with `?`, and filled them in any order. Several errors in one run, each in its own theorem, meant that few checks were wasted.
- **The parser's own reports.** Line, column, found and expected came nearly for nothing.
- **Generated equations** of each branch, listed by `doc` with their premises, carried the second half of (e).
- **`search` by shape** found `Set.containsInsertIff`, `List.memMapElim` and `Set.extIff` at once.
- **Proof fields.** Putting `balanced` in `Entry` made (a) one line, and made two of the breaks harmless.

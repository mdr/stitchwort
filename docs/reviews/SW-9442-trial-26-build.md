# Trial 26: `mk`, the thinking part of a build tool (SW-9442)

2 January 2027, compiler at `7e0ab92686`. Written by an Opus agent in the part of an experienced functional programmer
who is new to Stitchwort, from the guide, `docs/syntax.md`, `doc`, `search` and the compiler's messages. The program
is in [SW-9442-build](SW-9442-build), the small programs behind the findings in [SW-9442-probes](SW-9442-probes).

## Verdict
*Judged.* Yes, I would use it for this. The graph walk with sets, without fuel, needed one extra line to be accepted
as ending. All eight laws are proved, of the program that runs and not of a model of it. Every deliberate mistake was
caught by a proof or by the check that the walk ends, nearly always at a place that leads to it. I found no wrong answer in any way of running.

Two things would make me hesitate:
- A mistake deep in a proof can take 24 s to be told, where the right proof takes 0.4 s (finding 2). It happened on
  three of the seven checks it took to add phony targets, and it is when you change something that you need quick
  answers.
- A plain product of two numbers was refused with "ran out of resources" (finding 1).

## Times
Measured with `date`. The Mac didn't sleep.

| Step | When | Minutes |
|---|---|---|
| Guide read, program and the first proof file drafted, while the compiler was built | 10:57-11:08 | 11, before the clock |
| First check (3 errors), program working, 19 tests | 11:08-11:09 | 1 |
| (a) to (f) proved | 11:09-11:11 | 2, after the draft above |
| (g) what isn't listed is up to date | 11:11-11:13 | 1.5 |
| (h) levels | 11:13-11:14 | 1 |
| Statements tidied, random graphs, eight breaks | 11:14-11:16 | 2 |
| Odd inputs in four ways of running | 11:16-11:19 | 3 |
| Phony targets, program and proofs | 11:20-11:22:30 | 2.5, of which 1.5 waiting for refusals (one repeated to time it) |
| Probes, more comparisons, board and source | 11:22-11:29 | 7 |

These are an agent's minutes. Of use to others are the number of tries: (g) took 4 checks with errors or goals before
the clean one, (h) 2.

| Lines | Before phony | After |
|---|---|---|
| Program (`Graph`, `Levels`, `Read`, `Stale`, `Cli`) | 289 | 303 |
| `Spec.sw` | 69 | 70 |
| Proofs | 635 | 647 |
| Tests (19 by hand then 22, 3 over random graphs) | 134 | 139 |

5,000 rules. The `run` rows include loading and checking; the built program doesn't.

| | order, chain | stale, chain | levels, random |
|---|---|---|---|
| `build`, native | 0.05 s CPU, 39 MB | 0.08 s, 41 MB | 0.05 s |
| `run`, native | 0.4 s, 204 MB | 0.4 s | 0.4 s |
| `run --js` | 0.62 s, 227 MB | 0.54 s, 266 MB | 0.48 s, 199 MB |
| `run --machine` | 0.5-0.7 s | 0.5-0.7 s | 0.5-0.7 s |
| `run --reference` | 12 s | `why` stopped at 20 s | not run |

A chain of 100,000 works too, and no stack runs out: `order` takes about 2 s native (615 MB), 3 s as JavaScript (818
MB) and 7 s on the machine.

Checks: the whole project in 0.9 s from nothing but the library, 0.3-0.5 s as I worked. `audit` takes 3 s, `check
--counterexamples` 7 s. **Over 10 s: three checks (22 s, 19 s, 24 s), all of wrong proofs.** No right proof took over
a second.

## What is proved
`Spec.sw` has `Needs graph name other` by cases, and a definition for each law. All are of `graph.plan`,
`graph.cycle`, `done.stale` and `done.levels`, which the commands call.

| Law | Theorem | Note |
|---|---|---|
| a | `orderAfterNeeds` | of the needs that have a rule: a source isn't in the order, as there is nothing to build |
| b, c | `orderNoneTwice`, `orderOnlyNeeded` | |
| d | `orderAllNeeded` | of names with a rule |
| e | `planCycle`, `cycleIsCycle` | for `order` and for `mk cycles` |
| f | `finishedNoCycle`, `noCycleAnywhere` | the same two |
| g | `unlistedUpToDate` | and the converse, `listedOutOfDate`: what is listed is out of date |
| h | `levelsIndependent` | |

Not proved: that `why`'s chain is right, that each level is as low as it can be, and anything about the reading of the
files. Tests cover the first and the last.

**The reason to end.** The measure is `decreasing (open.size, todo.length)`, where `open` holds the targets that
aren't on the way down to here. It cost one line in the program (`let fewer := Set.removeSmaller open name present`)
and a name for an `if`. I needed no fuel, so there is no "ran out" case in the program or the laws. The price is that
the proofs go by `match induct`, with seven cases.

## Findings
### 1. Refused though right: a product of two computed numbers (medium)
`RefusedProduct.sw`:

```stitchwort
def same: Bool := (2.pow 64 - 1) * (2.pow 64 - 1) == 5
```

Expected: accepted. What happened, after 1 s:
```
[E-RESOURCE] Error: ran out of resources: it recursed more deeply than allowed
 5 │ def same: Bool := (2.pow 64 - 1) * (2.pow 64 - 1) == 5
   │ ───────┬──────  while checking this
   Note 1: this isn't a type error or a failed test: there's no answer within the limits
   Note 2: it happened while checking `same`
   Note 3: it ran out while unfolding `Nat.mul`
```

The same with `<=`, `.toText`, `"${…}"` and in a `test`. Accepted: the literal 18446744073709551616 in place of `2.pow
64`; the product as the whole body of a `Nat`, or under a `let` or a function. With `2.pow 20` it is accepted after
1.15 s, with `2.pow 16` after 0.16 s, with `2.pow 32` refused; so the cost grows with the *value*. It looks as if the
number is counted down one at a time when the type of an operand is looked for (judged, not traced). The message
points at the whole definition, not at the product; I had to take a list of 21 lines apart to find it.

Not on the board under these words. SW-9265 (done) and SW-6480 (done) are of the kind: a big number taken apart as
`Succ`s.

### 2. Slow: a wrong last step costs more with every `match` and `if` above it (medium)
`SlowWrongStep.sw` has one field too many at its end (`quiet.right.left`). It takes 7.0 s to say
```
[E-UNKNOWN-FIELD] Error: `Eq` has no field or function `left`
```

and `SlowWrongStepRight.sw`, without `.left`, takes 0.27 s. Each of the five `if`s above has nothing to do with the
error. By their number, measured:

| `if`s above | 0 | 1 | 2 | 3 | 4 | 5 |
|---|---|---|---|---|---|---|
| wrong | 1.4 s | 2.1 s | 2.3 s | 2.8 s | 3.8 s | 7.0 s |
| right | 0.27 s | 0.26 s | 0.28 s | 0.28 s | 0.28 s | 0.27 s |

In my project this was 23-24 s in `reasonFound`, both for this and for a `match` whose missing arm had become possible
(E-NONEXHAUSTIVE, 22 s). An unknown *name* in the same place is told in 0.7 s. `STITCHWORT_RETRY_METRICS=1` counts
3,016 failed `pure_first` and 577 failed `unfold_path` retries on the probe, and none that helped. An unknown field of
a type that is known, and a missing arm, could perhaps be final at once (judged).

Known in kind: SW-9419 (done, trial 23's step from 75 s to 16 s, with "18 whole passes over the body" left), SW-9405,
SW-9353. The growth with depth and this small program are new.

### 3. Misleading: in a case of `match induct`, memberships turn into `(match …)` and `.read` stops working (medium)
`ReadLost.sw`. The hypothesis `apart: ∀ (name ∈ m) => name ∈ open ∨ name ∈ path` is shown in a case as

```
apart: ∀ (name: Text) => (match m.get name with …) → (match open.items.get name with …) ∨ name ∈ path
```

and a fact matched out of it can't be read:
```
[E-NO-READING] Error: this test fact can't be read with `.read`
 16 │         | Inl free => shut.read free.read
    │                                      ──┬─ `(match open.items.get name with …)` has no reading, so it has no parts
    Note 2: `(match …)` is the `match` marked "this `match`" above, inside `Map.contains`, a library
    definition: source has no name for it. Prove this from the library's theorems about it …
```

Expected: `free: name ∈ open`, as I wrote it. Writing that type, `(free: name ∈ open).read`, is all it needs, and no
note says so. Cost: 1 min. I found no ticket.

### 4. Misleading: "`sink` doesn't call itself" of a function that does (low)
`NoInduct.sw`. Where a recursive function's measure is refused (E-DECREASING), every proof by `match induct` about it
says
```
[E-NO-INDUCT] Error: `match induct` needs `sink.induct`, and `sink` has none
Note: `sink` doesn't call itself, so it has no `sink.induct`: a proof about it splits as it does …
```

The first is the real error; the note is false. Other users of the function are
told rightly: "`walk` has an error, so 5 declarations here can't be checked until it's fixed". Met in the break "doesn't take the name from `open`". SW-9126 and SW-9110 (done) mended other reasons of
this message; I found no ticket for this one.

### 5. Missing: `rewrite` takes `x ∈ s` as a rule and not `x ∉ s` (low)
`NotInRewrite.sw`. `rewrite there then …` with `there: x ∈ s` settles an `if x ∈ s`. With `absent: x ∉ s`:
```
[E-REWRITE-RULE] Error: `rewrite` needs a proof of an equation
  this has type `x ∉ s`, which isn't an equation
```

The guide (ch. 10) says that after an `else`, `¬(p n = True)` "counts as `p n = False` too, for a rule that asks for
it"; here the fact is itself the rule. The way round is `Bool.falseOfNotTrue _ absent`, which the note could name. I
needed it twice. Cost: 30 s. SW-5828 (backlog) is near: `∉` and `∈` are treated differently.

### 6. Missing: nothing hints that `match induct` keeps a result fixed (low)
`InductFixed.sw`. Of `(ran: walk fuel todo sum = Some out): sum ≤ out`, the induction hypothesis for the inner call is
about the same `out`, so it can't be used. The statement has to say `∀ (out: Nat) => … = Some out → …` after the
colon, which the guide otherwise advises against (L-THEOREM-BINDERS; the lint let mine pass). An experienced user knows this from Coq or Lean. The
chapter's section on `match induct` doesn't mention it as far as I found, and it is the usual shape for a walk that
calls itself and then goes on.

### 7. Search: three queries that didn't find what is there (low)
`SearchNotIn.sh`.

- `?k ∉ ?m → Map.get ?m ?k = None` is refused: `∉` takes `?m` for a list, then `Map.get` wants a map
  (E-TYPE-MISMATCH). `(?m: Map _ _)` mends it.
- `Map.contains ?m ?k = False → Map.get ?m ?k = None` finds only `Map.getEmpty`, not `Map.getNoneOfNotMem`, which says
  it with `∉`. I proved that lemma again (`notThere`, 4 lines). I had thrown away the error output, so the first query
  looked empty; that part is mine.
- `List.find ?xs ?p = None → _` has `List.findNoneFails` as number 43 of 63, below theorems that have no such premise.

### 8. Small
- `Set.containsInsertIff` (a key of `s.insert key` is `key` or was in `s`) has no counterpart for `Map` that I could
  find in the source. I proved it (`oldOrNew`, 6 lines); it belongs in the library.
- `m.modify` on a `Map`: the message names no near function; it is `adjust`, and `Array` has `modify`.
- `2 ^ 64` is "unexpected character", without naming `.pow`.
- `doc List.groupBy` says "Theorems: none mention it", though `Map.getGroupBy` is its law (`groupBy` is
  `Map.groupBy`).
- `audit` warns that `orderAfterNeeds` may be vacuous: its search never makes an `order` that equals `before ++ [name,
  ..after]` (0 of 1,500; 8,251 with `--counterexamples`). Any law with "the list splits like this" gets the warning.
  33 of 44 theorems weren't searched.
- No property tests, as chapter 9 says. The generator I wrote by hand is 25 of the 74 lines of `Random.sw`.

## Wrong answers: none found
Measured, all outputs the same byte for byte:
- 75 runs of `mk` on odd files and arguments, each in native code, JavaScript, `--machine` and `--reference`: CRLF, a
  byte order mark, NUL, U+2028, U+0085, a lone CR, broken UTF-8, two spellings of é, letters outside the BMP,
  `__proto__` and `constructor` as targets, needs given twice, stamps of 2^53+1, 2^64 and 33 digits, `+5`, `1e3`,
  `0x10`, Arabic digits, a folder, no name.
- `Agree.sw`, 20 lines on texts, sets, maps, orders and large numbers: the same four, and `eval`
  once its escapes are undone.
- 3,000 random graphs, where `agrees` compares order, stale, why, levels and cycle with a slow reading of the rules:
  none disagrees in native code, JavaScript or on the machine.

## Breaks
One at a time, on a copy. "Tests" counts failures of 22. A check took 1.0-1.8 s.

| Break | Proof that fails | Tests | Does the message lead there? |
|---|---|---|---|
| A finished name isn't added to `done` | `walkWalks`: expected `Sound graph inner`, has `Sound graph (inner.add name)` | 8 | yes, both versions are named |
| `<=` for `<` in the stamps | `reasonTrue`: expected `time < changed`, has `time ≤ changed` | 4 | yes, at once |
| A level one too low | `belowAbove`: "this statement is false; a counterexample": one need at level 0 | 3 | the best of all |
| A cycle's last name left out | `closingIsCycle`: `after` and `[step, ..after]` aren't equal | 5 | yes |
| A name on the way down is treated as done (no cycle found) | both inductions: a case "binds 9 names, but this alternative has 8" | 6 | to the right branch, not to why |
| The way down isn't remembered | `walkCycles`: expected `other ∈ path`, has `name = other ∨ _q` | 5 | yes |
| The name isn't taken from `open` | the program: E-DECREASING, "that's `open.size < open.size`" | none run | yes; plus finding 4 |
| `seen` isn't updated in `Done.add` | `Sound.add`: expected `done.seen.insert name`, has `(done.add name).seen` | 2, only the random graphs | yes |

The tests written by hand miss only the last.

## The addition: phony targets
A line `.phony: all clean`. A phony target is always out of date, and so is what needs it.
- Program: 1 case of `Reason`, 1 `if`, 1 condition in the `find`, 1 line in the reader, and a `phony` argument through
  five functions. 52 lines touched, 14 more in all.
- Specification: 1 case, `IsPhony`, and the argument.
- Proofs: only `Stale.sw`, 12 lines more; 78 touched, most of them for the argument. (a) to (f) and (h) weren't
  touched and checked at once.
- 2.5 minutes, of which 1.5 were slow refusals (finding 2).

## What was good
- Nearly all of the first draft checked, from the guide alone: 3 errors in the first 200 lines.
- `?` in a proof, and `match induct … with ?`, which lists each case with its facts.
- The fix in the message: the missing import, the missing arms written out with names, the brackets for an inner
  `match`.
- A false statement is met with a counterexample in the terms of the program.
- `Files.simulate`: the whole command tested without a disk.
- Speed: under a second for 640 lines of proofs, as long as they are right.

## Not done
Patterns such as `%.o: %.c`; a proof about `why` or the reading; `--reference` on the 5,000 random rules; the 5,000 in
a browser.

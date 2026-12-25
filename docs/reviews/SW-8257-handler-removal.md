# SW-8257: what handler removal costs in long rows, and what it leaves

24 December 2026. Sections 1 to 4 are the counts, made before anything was changed; changes 2 and
3 of section 4 have been made since, and section 5 is the case for 2. Compiler: `main` at
`08e0b875b1` (batch 52) with the temporary counters of
[counters.patch](SW-8257/counters.patch). Shared machine, load 7 to 11.

## In short

1. **The build time is one function.** `maps::rules`, which reads how a call's row is turned
   into its caller's, is 94 to 99% of handler removal. It is asked the same 26 to 39 questions
   6 to 10 times each, and each answer costs twice as much for each ability more.
2. **The same doubling makes programs slow at 9 abilities.** Past 8, reading one mapping runs
   out of its 20,000 steps, and the handler stays. The same loop takes 84 ns a round under 8
   handlers and 9,400 ns under 9.
3. **A service gains nothing from handler removal today**, at any number of abilities. One
   ability in the row whose operations are resumed (`Log`, `Clock`, `Net`, `Sql`) is enough to
   leave the handlers. In a request handler over six such abilities, none of their handlers is
   removed, and each operation costs 4 to 14 µs.
4. **The extra conversion of SW-7986 and SW-8067** is one per operation, natively too, where
   the handlers are left: 1.7 µs of 4.1 in `askedIn`. The mirror-image nesting lost the same
   conversion. Removal takes it away where it applies.

## 1. The counts

Programs: [grow.py](SW-8257/grow.py) `K 30 1` (from SW-7623's lane): K abilities that can only
stop and `State Nat`, 30 functions. One run each. Only one round of translation was needed in each.

| K | `rules` calls | different mappings | fuel, all calls | most in one call | out of fuel | time in `rules` | all of `apply` |
|---|---|---|---|---|---|---|---|
| 6 | 222 | 35 | 393,946 | 7,661 | 0 | 497 ms | 526 ms |
| 7 | 251 | 37 | 658,449 | 10,203 | 0 | 1,008 ms | 1,044 ms |
| 8 | 320 | 39 | 2,121,300 | 20,000 (the cap) | 42 | 3,905 ms | 3,955 ms |
| 9 | 247 | 26 | 2,098,045 | 20,000 (the cap) | 64 | 2,607 ms | 2,664 ms |

Every failure is out of fuel; no mapping had a shape the reader doesn't know, none was nested
too deep, none had over 64 rules.

**Nothing else in `apply` grows.** At 6, 7, 8 and 9: composing renamings 0.6, 0.8, 1.1, 0.6 ms;
making the dispatches under catches 1.1, 1.3, 1.6, 1.1 ms; `losing` and `calls_of` under
0.3 ms; the optimiser's second run 7 to 9 ms. Limits never reached: views (at most 128 of 256),
the size allowance (at most 2,981 nodes of 32,768), twins.

**What was left unremoved, and by what.** These are the 12, 23, 63 and 100 that SW-7623 saw.

| K | already under 3 catches (`MAX_CATCHES`) | mapping out of fuel | mapping at a handler whose row holds nothing else | all |
|---|---|---|---|---|
| 6 | 12 | 0 | 0 | 12 |
| 7 | 23 | 0 | 0 | 23 |
| 8 | 21 | 42 | 0 | 63 |
| 9 | 35 | 64 | 1 | 100 |

(26, 30, 34 and 38 more are in twins asked for only because a table lists every function of
one arity, such as `sigId`'s; they aren't sites of the program.)

### The law

A row mapping is a chain, one link per ability: `sigCase(first, rest)` is
`MkSigMap(caseInject(first, rest), caseReply(first, rest))`. **`rest` is written twice**, and
the reader works out a constant afresh each time it meets it. So the last of K links is worked
out 2^K times. For one mapping of the whole row (`stops-in` below) the fuel is:

| K | 6 | 7 | 8 | 9 |
|---|---|---|---|---|
| fuel | 2,457 | 5,293 | 11,809 | over 20,000: fails |

- **What doubles:** the fuel of one reading (2.15 and 2.23 times). The number of calls hardly moves.
- **Why 9 is cheaper than 8:** `FUEL` = 20,000 is reached. More mappings stop at the cap, and what
  is under them is not translated, so there are fewer calls (247 for 320) and a third fewer
  mappings. The total fuel is the same at 8 and 9; a step costs less (1.2 µs for 1.8), I think
  because values copied at each step are smaller when a reading is cut off. That last part is
  inferred.

### If the answers were kept

Measured with a switch in the counting build: the answer kept by the mapping's code for one
translation of the program.

| K | `rules` runs | `apply` before | `apply` with answers kept |
|---|---|---|---|
| 6 | 35 | 526 ms | 125 ms |
| 7 | 37 | 1,044 ms | 198 ms |
| 8 | 39 | 3,955 ms | 418 ms |
| 9 | 26 | 2,664 ms | 170 ms |

This takes away the repeats (4 to 16 times less time), **not the doubling**: the fuel is still
72,552, 109,700, 263,437 and 217,421, and the failures at 8 and 9 are still there (5 and 7
different mappings). It is built on its own (`maps::Mappings`), for the time it saves.
The lowered code (`STITCHWORT_DUMP_IR='*'`) and the output of twelve programs are the same bytes
with answers kept and without: `grow.py` at 6 to 9, five of section 2's loops, `service.sw`,
`askedIn` and `countedIn`.

## 2. Do programs run slower?

[loops.py](SW-8257/loops.py) makes a loop under K handlers; [time.py](SW-8257/time.py) times it:
native code, processor time a round, the median of three, less the start. "Left" is
`STITCHWORT_DIRECT_HANDLERS=0`. No instruction counts: the machine has no counter I may use.

**The state's handler innermost, K−1 abilities that only stop outside it.** Two operations a round.

| K | removed? | ns a round | with handlers left |
|---|---|---|---|
| 2 | yes | 40 | 6,500 |
| 4 | yes | 58 | 8,000 |
| 6 | yes | 68 | 9,100 |
| 7 | yes | 70 | 9,900 |
| 8 | yes | 84 | 10,600 |
| 9 | **no**: mapping out of fuel | **9,400** | 11,300 |

**The state's handler outermost, K−1 catches inside it.**

| K | removed? | ns a round | with handlers left |
|---|---|---|---|
| 2, 4 | yes | under 200 | 4,200, 9,600 |
| 5 | **no**: more than 3 catches | 4,600 | not run |
| 6 | **no**: the code under the catch is a variable it doesn't read | 9,600 | 15,000 |
| 7 | **no**: the same | 10,400 | 17,400 |
| 8 | **no**: more than 3 catches | 12,200 | 20,000 |
| 9 | **no**: the same | 15,400 | 22,400 |

With the limit raised to 5 in the counting build, 5 abilities take under 200 ns; 6 to 9 are still
left. Why the code is a variable there I did not trace.

**K abilities that resume** (counters). One operation a round.

| K | removed? | the innermost's operation, ns | the outermost's, ns | outermost, handlers left |
|---|---|---|---|---|
| 2 | no | 1,500 | 2,200 | 2,200 |
| 4 | no | 1,500 | 4,400 | 4,600 |
| 6 | no | 1,800 | 6,800 | 6,800 |
| 7 | no | 1,800 | 8,200 | 8,200 |
| 8 | no | 1,900 | 7,800 | 6,000 |
| 9 | no | 1,900 | 7,200 | 8,600 |

Never removed, from K = 2: "its row may hold an operation that can be resumed". An operation costs
about 1.5 µs and up to 1 µs for each handler it passes. (From 7 the runs vary by a half; read
them as "about the same".)

**A request handler.** [service.sw](SW-8257/service.sw): one route, `respond` over `Net, Log, Clock,
Sql Shop`, the author's `Audit` and `Quota`, `Fail` and `Throw ApiError`, through
`Http.answer`, each handler a model with a state. None of the handlers of those abilities is removed,
and the request takes the same time with the pass on and off: **162 µs** and 162 µs.

What the handlers cost there, from the same program with ten more of one operation in a request:

| operation | handler's place | µs each |
|---|---|---|
| `Clock.elapsed` | innermost | 3.6 (runs from −4 to 7) |
| `Audit.saw` | second from outside | 13 (runs from 7 to 15) |
| `Log.log` | outermost | 14 |

A request performs one of each of the six. Reading the other three off that line gives about
56 µs, **a third of the request** (estimated).

Not measured: a service on its real handlers (`Net.real`, `Sql.overPostgres`), under `IO` and
`Partial`. Some of those have no state, which is a second reason the pass leaves them.

## 3. The extra conversion

Before: a compiler of 10:30 on 24 December with the library of `f28225de3d`, ahead of both
changes. After: batch 52. JavaScript by [conversions.mjs](SW-8257/conversions.mjs), 200,000 elements;
native by `time.py`, 800,000 elements (300,000 for `searchedIn`).

| function | conversions an element, before → after | JavaScript, ns an element | native, ns an element |
|---|---|---|---|
| `askedIn` | 0 → 1 | 3,424 → 3,107 | 2,362 → **4,062** |
| `emittedIn` | 0 → 1 | 2,832 → 3,689 | 1,713 → 2,338 |
| `searchedIn` | 2 → 4 | 10,552 → 13,527 | 7,700 → 9,833 |
| `countedIn` | 0 → 1 | 3,234 → 3,359 | 887 → 837 |
| `askedChecked` (`Fail` inside) | 1 → 0 | 3,364 → 3,472 | 4,900 → **3,937** |
| `countedChecked` (`Fail` inside) | 1 → 0 | 3,616 → 3,890 | not run |

- The conversions were counted in JavaScript. Native code runs the same `%EffectTranslate`; there I
  have the times and the code, not a count.
- **It costs natively, where the handler is left:** 0.6 to 2 µs an element. In JavaScript the times
  move by less than they vary, but for `emittedIn` and `searchedIn` (up by about 30%).
- **Handler removal takes it away:** `countedIn`, the one with a state, is one loop before and
  after, the same code but for names.
- The two orders by hand. `Fail` outside `Env`: the handler wants `{Env, Fail}`; the row was written
  `{Env, Fail}` and is now `{Fail, Env}`, so each operation is swapped on its way. `Fail` inside:
  the catch wants `{Fail, Env}`, which the row now is. A service catches `Fail` innermost, once a
  request (`Http.answer`), so it is on the winning side.

## 4. What I would change, by what a running service gains

| | Change | Expected effect | Size | Kind |
|---|---|---|---|---|
| 1 | Stages 4 and 5 of [open-row-handlers.md](../proposals/open-row-handlers.md) (§2.4 a pause at an operation of an unknown handler; §2.5 several known handlers at once), stage 5 first | The only one a service would notice: up to a third of the request above, 162 to about 105 µs. Estimated from the table in section 2 | Large: several lanes; the design exists | Rules: which handlers are removed |
| 2 | The reader keeps a constant as a name and works it out when it is looked into, so `rest` is worked out once per question | Fuel from 2^K to about K² a mapping. Removal works again at 9 and more: 9,400 to about 90 ns a round in the first table. Builds as in 3, and no doubling. Estimated | Small: `maps.rs`, some 30 lines, and a test that counts fuel at 9 | Work, but **at 9 and over (8 in some programs) it removes handlers it now leaves**, so it needs the usual look at what comes out |
| 3 | Keep each mapping's rules for the length of `apply` | Builds only: 0.4 s less at 6 abilities, 3.5 s at 8. Measured. No program runs differently | Small: a map in `Twins`, some 10 lines | Work only |
| 4 | Read the code under a catch through the variable that holds it, and then raise the limit of 3 catches | 4 or more catches inside one state: 5 to 15 µs a round to under 0.2 (measured at 4 catches, estimated beyond). A service catches two (`Fail`, `Throw`), so it gains little | Small to medium; the cause at 6 is not traced | Rules |
| 5 | Nothing for the extra conversion | 1 and 2 take it away where it matters | none | |

I would do 2 and 3 together in one lane: 2 alone leaves each question asked 6 to 10 times, 3 alone
leaves the cliff at 9. Then 1, as Matt's decision, since it is the one that changes a service.

## 5. Change 2: a constant worked out when it is looked into

**What is put off.** The reader (`direct/maps.rs`) runs a mapping's code on an operation of which
only the wraps are known. Where the code named a constant, the reader ran the constant's code there
and then. Now the value is the constant's name, with the depth it was named at (`Sym::Constant`),
and its code runs when a `match` or a call needs to know what it is (`Reader::force`), once for each
reading. Nothing else is put off: arguments, fields and `let`s are run where they stand, as before.

**Why it gives the same rules wherever it gave rules before.** Take a mapping the old reader reads.

1. *The same values.* Constants are closed, and the code has no effects, so a constant's value does
   not depend on when it is worked out. The program itself works a constant out at its first use and
   keeps it (`GlobalKind::Constant`), as the reader now does.
2. *The same questions.* A reading asks for one more wrap (`Stop::Split`) only where the code
   matches on the operation, and a closed constant never holds the operation. So putting it off
   moves no such question, and the ways of wrapping are tried in the same order.
3. *No more steps.* Each constant the new reader works out, the old one worked out too, there or
   where it was named, and at least as often. So the new fuel is at most the old.
4. *No deeper.* A constant's code runs at the depth it was named at, wherever it is looked into, so
   each step has the depth it had. (Run at the depth of the `match` instead, as first tried, it
   could go deeper; no mapping that both read did.) How many constants may be under way at once is
   limited too, to 64, for the stack's sake. In the old reader each of those ran inside the one
   before, at least a level deeper, so a mapping that needs more was over the old limit as well.

**What it can read that the old one could not:** a mapping that ran out of fuel, or that holds code
the reader does not know in a part no operation reaches. The second gives rules that are right for
every operation there is; none was met.

**The two compared.** Both readers over every closed mapping that a program writes and every one
that the pass asks for ([readers.patch](SW-8257/readers.patch), `STITCHWORT_8257_BOTH=1`):

| | read by both | the same rules | out of fuel before, read now | the same rules as the old reader with 100 times the fuel | read by neither |
|---|---|---|---|---|---|
| 24 generated programs, 8 to 10 abilities | 849 | 849 | 332 | 332 | 81 |
| the library, with its tests | 49 | 49 | 0 | | 0 |

A mapping is counted once for each program, and again if the pass asks for it. Two of the library's
and some of the programs' are not closed; neither reader is asked for those. Most steps for one
mapping that both read: 19,967 before, 1,575 now. None took more steps, and none went deeper.

**Programs that would show a handler wrongly removed.** [shapes.py](SW-8257/shapes.py) makes them:
handlers of one ability nested, clauses that never resume, resume once or twice, the state inside and
outside catches, `Fail` and `Throw` in both orders, and clauses that perform. Each prints every
answer and final state. All 32 (29 from it, 3 from `grow.py` and `loops.py`) print the same on the
reference evaluator, on the machine and as native code, with handler removal off, on with the old
reader, and on. (Eight of them ran before the depth of point 4 was settled.)

| abilities | programs | with other handlers removed than before |
|---|---|---|
| 8 | 14 | 1 (`grow.py 8 30 1`) |
| 9 | 15 | 8 |
| 10 | 3 | 1 |

One more at 9 has one twin fewer. The programs of `shapes.py` at 8 whose handlers can be removed stay
under the fuel, so nothing changes there.

**The price.** One compiler, with the old reader (`STITCHWORT_8257_EAGER=1`) and the new. Lowered code
is the text of `STITCHWORT_DUMP_IR='*'`, which leaves out the entry point; the binary includes the
runtime, about 6.4 MB. Build is the processor time of `build --native` with the check cached, the
lesser of two runs, on a machine at load 6 to 14, where one program's runs differ by up to half.

| program | lowered code, KB | | binary, MB | | build, s | |
|---|---|---|---|---|---|---|
| `shapes.py 9 4 1 near` (14 twins to 316) | 293 → 1,682 | 5.7 times | 10.2 → 12.1 | 1.19 | 7.23 → 7.59 (medians of 5) | 1.05 |
| the workshop service of the guide's chapter 14 | 4,720, the same code | 1 | 25.2, the same | 1 | 8.76 → 8.88 (medians of 3) | 1.01 |
| `grow.py 8 30 1` | 726 → 643 | 0.89 | 14.0 → 13.1 | 0.94 | 13.4 → 13.6 | 1.02 |
| `grow.py 9 30 1` | 1,240 → 1,188 | 0.96 | 16.9 → 16.5 | 0.98 | 34.0 → 33.6 | 0.99 |
| `shapes.py 9 4 2 near` | 435 → 486 | 1.12 | 10.1 → 10.7 | 1.07 | 6.3 → 3.9 | 0.62 |
| `shapes.py 9 4 3 near` | 374 → 518 | 1.39 | 9.9 → 10.6 | 1.06 | 6.1 → 6.0 | 0.99 |
| `shapes.py 9 4 4 near` | 901 → 527 | 0.58 | 11.9 → 11.1 | 0.93 | 7.7 → 5.8 | 0.74 |
| `shapes.py 9 4 5 near` | 272 → 530 | 1.95 | 9.9 → 10.8 | 1.09 | 4.6 → 4.3 | 0.95 |
| `shapes.py 9 5 4` | 486 → 475 | 0.98 | 10.7 → 10.6 | 0.99 | 5.1 → 6.3 | 1.22 |
| `shapes.py 10 4 1 near` | 314 → 284 | 0.90 | 10.2 → 10.0 | 0.97 | 6.0 → 4.1 | 0.68 |
| `loops.py stops-in 9` | 16 → 1.5 | 0.09 | 6.7 → 6.5 | 0.97 | 1.3 → 1.1 | 0.89 |

No binary and no build is near twice. Only lowered code is, in the first row. That program runs in
4 ms both ways, most of it starting up. The allowance for twins (32,768 nodes) is as it was.

**The cliff, and where the nesting limit takes over.** `loops.py stops-in`, native, ns a round, 300,000
rounds, load 13:

| abilities | before | after | the longest mapping: steps, depth |
|---|---|---|---|
| 9 | 9,533 | 100 | 1,575, 56 |
| 10 | 10,333 | 67 | 1,945, 63 |
| 11 | handler left | 11,167: handler left | stops at depth 64 |
| 12 | handler left | 11,000: handler left | stops at depth 64 |

The clock counts in hundredths of a second, so 67 and 100 are the same.

The fuel ran out nowhere. The depth limit of 64 now comes first: in this loop from 11 abilities, and in
the generated programs in some rows of 10, where 81 of the mappings above stop at it after 1,500 to
2,100 steps. Their handlers stay, as today. Neither limit was raised.

## Repeating it

    git apply docs/reviews/SW-8257/counters.patch      # at 08e0b875b1; not for main
    python3 docs/reviews/SW-8257/grow.py 8 30 1 > g8.sw
    STITCHWORT_8257=1 STITCHWORT_8257_KEYS=1 stitchwort run g8.sw
    python3 docs/reviews/SW-8257/loops.py stops-in 9 > l.sw   # stops-out, resumes-in, resumes-out
    stitchwort build --native l.sw -o l.on
    python3 docs/reviews/SW-8257/time.py 100000 ./l.on

Section 5: `git apply docs/reviews/SW-8257/readers.patch` at the head of the lane, then
`STITCHWORT_8257_BOTH=1` or `STITCHWORT_8257_EAGER=1` for any run or build, and
`STITCHWORT_8257_DIR=<folder of programs>` for the test `handler_direct::the_shapes_agree` that it adds.

`STITCHWORT_8257_MEMO=1` keeps the mappings' rules, `STITCHWORT_8257_CATCHES=N` replaces the
limit of 3. The counting switch prints one block a round of translation, then one for the pass.

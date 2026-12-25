# SW-8257 B: a second reading of the lazy constants

25 December 2026, of `04ddef221a` merged with batch 58 (`7a8f77eacd`), so with SW-7623. The code
was read before the author's argument. Lines are of `crates/rt/src/direct/maps.rs` unless named.

## Verdict: merge

No fault found, in the code or by running it. A constant not yet looked into either is worked out
before anything depends on it, or makes the whole mapping unread, which leaves the handler to the
runtime. No path gives a wrong renaming.

Three things to know, none of which stops the merge:

1. **Program output alone can't show every wrong renaming.** The pass has a second check (an
   operation renamed to another ability's place is left to the runtime), and under the subtlest
   mistake I injected 4 of 8 programs still printed the right answers. Comparing the rules
   themselves caught it in all three of those four that I compared. So the evidence to rely on is
   the rule comparison, the author's and the one below.
2. **`docs/reviews/SW-8257/service.sw` no longer checks on batch 58**: `Sql.table` has changed. I
   ran an adapted copy.
3. **The commit has no test of the reader itself**, only the program at nine abilities. Six small
   ones are in [tests.rs](SW-8257-review/tests.rs), passing, not added to the crate.

## The questions

**1. Every place that looks at a `Sym`.**

| Where | A constant not looked into |
|---|---|
| the mapping itself, 131 | forced |
| `match`, 339-355 | forced; `_ => Unknown` can't be reached by one |
| a call, 385 | forced, before the arguments are counted; so `inject` and `reply` at 150-152 are too |
| the renamed operation, `wraps`, 262-273 | not forced: `None`, the mapping isn't read |
| the answer, 156 and 168 | not forced: `Ok(_) => None`, not read |
| fields, captures, arguments, `let`s, 276-337 | copied as it is |

The two places that don't force it are right not to. The value there would have to be
`Sym::Operation` or `Sym::Answer`, which no constant is (question 5), so the old reader also gave
`None`. No code compares two `Sym`s: the derived `PartialEq` isn't used. None leaves the reader: a
`Rule` holds only sides, and `wraps` is the only way from one to the other.

**2. The depth it was named at.** A constant kept from a shallow place can be used at a deep one,
where working it out would have passed the limit. So whether a mapping is read does depend on the
order of reading; what it is read as doesn't, since the value is the same wherever it is worked out.
`the_order_of_looking_changes_whether_a_mapping_is_read_never_how` shows both. The order is fixed by
the code, and each mapping starts with a new `Reader` (124), so the same program always gives the
same answer. The limit is there for the stack only. That stays bounded: at most 64 constants under
way (374), each at most 65 deep. A chain of 25, each looking into the next from near the limit, fits
8 MiB in a release build; the compiler has 64.

**3. A `Stop` inside `force`.** `forcing` is not taken down again (378 returns first), and the
constant is not kept, which is right. The reader is used again only after `Split` and `NoOperation`
(160, 167). Both come only from a `match` on `Sym::Operation` (352, 353), and there is none inside
`force`: it starts with no locals and no captures (378), and `Operation` is made only by `wrapped`,
called only at 148. So only `Unknown` can leave `force`, which ends the reading at 168. The fuel
spent before a `Split` stays spent, as before.

**4. Constants that name themselves.** One that is only itself, or two that are each other: 64 steps
of `forcing`, then `Unknown`. One that looks into itself: the same. One that holds itself in a
field is read as far as it is looked into; as the operation or the answer it gives `None`. A constant
that is a function holding something: what it holds is a value of the constant's own code, so closed
too. A value can't depend on where the constant is named: its code sees nothing of that place. All
are in `tests.rs`. The lowering makes none of the first three.

**5. "It is closed": true, and by construction.** It doesn't rest on what the lowering makes. A
constant's code runs with an empty environment and no captures, so a stray `Local` or `Captured` in
one is `Unknown` (301-305). `Answer` is made only at 152 and `Operation` only at 148. A constant can
be a real operation (`lower.%1`, `R (L (%get ()))`), but that is a constructor, never the symbol;
as `inject`'s result it gives `None`.

What is new is that a constant nobody looks into is not run, so a mapping with an open goal, or code
the reader doesn't know, in an unused place can now be read. The program wouldn't run that code
either: it works a constant out at its first use.

**6. The edge.** A mapping is all or nothing: `rules` returns `None` from every way of wrapping that
isn't understood (146, 158, 168), and rules collected so far are dropped. In `handlers.rs`:

- one unread mapping leaves *that computation* to a residual fold, `Translate` and all (3543-3551),
  while mappings that were read are used round it. So yes, one handler can be removed in one part of
  a program, or of one function, and left in another. That is how the pass worked before;
- round `Partial` code, where there is no such fallback, the whole site is left (840);
- what the residual folds under a catch rename by (`renaming`, 2145) is `Unreachable` where there is
  no rule, so a gap in the rules would matter. There is none: a side is left out only for
  `NoOperation`, and any other way of not finishing gives `None`.

Six mappings in three of my programs of ten abilities (`r10-cross`, `r10-outside`, `r10-own`) are past
the depth limit beside others now read. In each the runtime routes fewer operations than before, and
the answers are right.

## The runs

One compiler of this tree with switches for the old reader, the rule comparison and the injected
mistake ([switches.patch](SW-8257-review/switches.patch), not committed to the code); the branch's own
binary gave the same code as its new reader on all of the twelve and the service.

**The twelve programs.** Old reader against new, code with the entry point, and output:

| | code | output |
|---|---|---|
| `g6`, `g7`, `stops-out-4`, `askedIn`, `countedIn`, `stops-in-8`, `stops-out-9`, `resumes-out-9` | the same | the same |
| `service`, adapted | the same (9,566 lines) | the same |
| `g8`, `g9`, `stops-in-9` | changed, as the author reports | the same |

The workshop service of the guide's chapter 14 also lowers to the same code.

**8 abilities, 120 functions** (`grow.py`'s `g8-120`): `build --native` finishes, at most 2.88 GB with
either reader. The code differs (160 twins, 116 before); all 120 lines are the same natively from
both and on the machine from the new. Processor time, two builds each, in turn: 48 and 56 s
now, 68 and 61 with the old reader.

**New programs.** [rows.py](SW-8257-review/rows.py) `K SEED FEATURE...`: a loop over K abilities run
from 40 states, each stop met on some of them, each handler with its own answer, the state printed.
The features are states in states, one ability at two types, a clause that performs its own ability,
handlers in functions generic in their row (with the row's other abilities before and after), `Fail`
and `Throw` through several handlers, resumptions used twice and kept, operations in `List.map` and
`List.foldLeft` callbacks, the state outside catches, the step as a function value, and `Partial`.
Each ran on the evaluator, then on the machine and natively with removal off, the old reader, and the
new ([compare.py](SW-8257-review/compare.py)).

| programs | | all seven runs agree | other code than the old reader | fewer operations through the runtime |
|---|---|---|---|---|
| 9 abilities, one feature, three seeds | 39 | 39 | 38 | 34 |
| 9, two or three features | 15 | 15 | 15 | 8 |
| 10 | 6 | 6 | 6 | 6 |
| 8 | 3 | 3 | 0 | 0 |
| 8 to 10, with `Partial` | 24 | 24 | 0 | 0 |

So **48 of 87 programs test a handler that the new reader removed and the old one left**, by the count
of operations at run time; in 11 more the code changed but not that count. None routes more. The 24
with `Partial` test nothing new, and couldn't: round `Partial` code only a handler with at most three
catches inside it is removed, so its rows never get long enough for the old reader to run out.

**The rules themselves**, for every closed mapping of those programs (counted again where the pass
asks for it):

| read by both | the same rules | only by the new | the same as the old with 100 times the fuel | by neither |
|---|---|---|---|---|
| 490 | 490 | 458 | 458 | 26 |

In four of the programs I also compared steps and depth: of the 38 mappings that both read, none took
more steps or went deeper. The most for any mapping read was 1,945 steps, and depth 63 of 64.

**The injected mistake**: `force` gives another constant's value, once.

| which | what happened |
|---|---|
| the first other mapping | not read any more: the handler stays, the answers are right (3 programs) |
| the first that still reads as a renaming | the run panics (5 of 5 programs) |
| the one nearest the right renaming, one rule off | by output, 4 of 8 programs fail (a panic, or no end in 60 s) and 4 print the right answers; by the rules, `DIFFERENT` for all 34 mappings of three of those four, and for none without the mistake |

The outputs that stayed right are the second check at work (`handlers.rs` 3851 and 3869): the
misnamed operation isn't of the ability at that place, so the computation is left to the runtime
under its original mapping. That check covers operations known at compile time, of abilities of
different types. It would not see two places of one ability (`own`), or the renaming inside a
residual fold.

## Not checked

- Rows the language refuses: a written row, or one put in place of a row variable, may name an
  ability once, whatever its types (`E-DUPLICATE`). Repeats come only from generic code.
- That the outputs would show an operation answered quietly by the wrong handler: no injected mistake
  did that. Each made the run fail, or changed no answer.
- The library's own mappings (the author's 49), `aoc/`, `games/rogue`, the JavaScript backend.
- Speed, build times and code size, which weren't mine. In passing: `c9-2-states+cross` goes from 3
  twins to 285, with 0 refused by the allowance.
- The rest of handler removal, except where a rule or a `None` goes into it.
- The existing tests; only the six in `tests.rs` were run.

## Repeating it

    git apply docs/reviews/SW-8257-review/switches.patch     # at 7a8f77eacd; not for main
    python3 docs/reviews/SW-8257-review/rows.py 9 1 generic > p.sw
    python3 docs/reviews/SW-8257-review/compare.py BINARY STD CACHE p.sw
    python3 docs/reviews/SW-8257-review/compare.py BINARY STD CACHE --wrong p.sw

The table's programs: `rows.py 9 S F` for S 1 to 3 and each feature but `partial`; `9 101` to `9 115`
with the pairs listed in [pairs.txt](SW-8257-review/pairs.txt); `10 1` with `states`, `generic`,
`cross`, `library`, `own`, `outside`; `8 1` with the first three; `8 7`, `9 7`, `10 7` with `partial`
alone and with each of `cross`, `states`, `generic`, `library`, `value`, `answer`, `outside`.
`tests.rs` goes at the end of `direct/maps.rs`.

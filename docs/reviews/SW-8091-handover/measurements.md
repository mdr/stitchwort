# SW-8091: where the steps of one `cases` split go

24 December 2026, lane/SW-8091. Measured, not guessed, unless a line says
"estimated". Nothing here is fixed yet.

## The answer

**80 to 90% of a split on the lend proof is the search for what to split,
reading the same large values back again and again.** On `lendKeepsOneLoanEach`
the first three splits cost 18.9 million steps, of which 16.3 million are
read-backs made by `Finder` in `crates/elab/src/cases.rs`. One case's search
reads about 45 to 55 times the goal's size. Computing the goal, abstracting the
scrutinee, the motive and the closers together are the other 10 to 20%.

The handover's guess (the goal is read back whole many times) was right, but
the place was not `generalised_read` or `generalised_bind`: each of those reads
it a few times, the search about 70 to 90 times.

## How it was measured

- `STITCHWORT_TRACE_CASES=<declaration>` (new, on this branch;
  `docs/testing.md`, "Debugging inference"). Steps are the ones the 20 million
  limit counts. A step belongs to the innermost phase running, so the phases
  add up to the split exactly; what no phase covers is printed as `elsewhere`
  (1 step in each of ProbeD's splits).
- `STITCHWORT_BIG_READBACK=1` beside it, for the number and size of read-backs.
- `counters-on-top-of-the-trace.patch.txt`, not in the code: how many of the
  steps read a value already read in the case (by address), what the last
  resort's atoms cost, and how many chains the survey found.
- The handover's figures (7.2, 9.2, 2.9 million) used `Budget::clock`, which
  also counts the recursive passes' visits. The limit doesn't, so the figures
  here are a little lower.
- ProbeD's library (c40034bd84) is refused by a current binary, which needs
  `Crypto` in the prelude. Its `std` with the current `Base64`, `Crypto`,
  `Entropy` and `FieldOf` folders copied in is accepted, and gives the same
  error with the same three splits as the older binary on the untouched tree.

## `lendKeepsOneLoanEach` (ProbeD): reproduced, 20,000,000 steps, 3 splits

| | Split 1, `way` | Split 2, the books test | Split 3, the readers test |
|---|---|---|---|
| Goal, nodes unfolded | 21,755 | 21,745 | 19,994 |
| **All steps** | **6,992,983** | **9,077,372** | **2,782,033** |
| Search: read-backs | 6,107,034 (87%) | 8,040,267 (89%) | 2,194,504 (79%) |
| Search: walking, computing | 64,493 | 123,576 | 6,087 |
| Motive written and checked | 216,816 | 293,976 | 274,784 |
| Generalise: goal and hypotheses read unfolded | 182,144 | 231,943 | 65,959 |
| Generalise: search as written (`as_written`) | 178,049 | 93,291 | 68,423 |
| The arms' goals | 118,931 | 128,680 | 122,109 |
| `too_large_to_split` | 113,699 | 126,755 | 31,200 |
| Generalise: bind, compute the scrutinee | 42 | 15,247 | 12,455 |
| All closers | 11,759 | 23,583 | 6,069 |
| The rest | 16 | 54 | 443 |

The fourth case runs out inside its search, 1.13 million steps in.

Read-backs by the search:

| | Split 1 | Split 2 | Split 3 |
|---|---|---|---|
| Number, all sizes | 1,213 | 1,251 | 1,253 |
| Of 2,000 nodes or more | 69 | 87 | 87 |
| Their share of the nodes read | 97% | 98% | 97% |
| Nodes read, in goals | 43 | 55 | 53 |

Outside the search the whole goal is read back about seven times a split, and
(from the code, not counted) evaluated about three times: the unfolding check,
the motive, the arm's goal. The read-backs:
`too_large_to_split`; `generalised_read`; `as_written`'s folded read and its
unfolded result; the motive written for its check; `branch_goal`; and
`known_in`'s rebuild for each arm.

### Why the search reads so much

The goal is a chain of about 18 stuck calls, each waiting for the next, and
each about as large as the goal (15,589 nodes, 15,587, 15,585, 15,569, …
8,279). In each case:

| Who reads | Split 1 | Split 2 | Split 3 | Needed |
|---|---|---|---|---|
| `last_resort_atom`, called at every link of the chain (`has_meta`, `is_known`, `split_field`) | 2,719,324 | 4,210,543 | 1,173,213 | `chain` keeps only the last link's answer, and uses it only where no atom was found. An atom was found in all three: none of this was used |
| `survey_chain` (SW-939, two chains that meet): every link, then again at each inner call the walk starts from | 3,146,253 | 3,265,754 | 898,269 | One chain qualified in each case, so nothing could meet |
| `is_known` and `has_meta` on the atoms | 241,456 | 563,968 | 117,302 | Once an atom |

(The three rows are within 0.3% of the read-backs in the table above.)

A cache of read-backs by the value's address would save 1.96, 3.75 and 1.69
million (32%, 47% and 77% of the reads are of a value read before in the case).
The rest are links that are different values but contain one another.

## `lendKeepsBooks` (ProbeC): reproduced, and a different problem

`E-CASES-BUDGET` with 3 atoms, but they are split over and over: **24 cases,
15 of them split**, in the first attempt.

| Case | Split | Steps |
|---|---|---|
| 1 | `lend book reader today`, as data | 3,236,120 |
| 3 | `o✝` | 647,865 |
| 5 | `o✝` | 848,707 |
| 6, 7 | `o✝`, `rest✝ (Known library way)` | 968,792; 1,663,160 |
| 8 to 13 | one operation taken apart, 4 splits | 4,996,583 |
| 14 to 19 | the next one, the same | 5,080,402 |

| First three splits | 1 | 3 | 5 |
|---|---|---|---|
| Goal; with hypotheses, nodes | 19,388; 19,393 | 4,275; 21,424 | 3,337; 20,596 |
| Search: read-backs | 2,720,060 | 242,078 | 437,834 |
| `too_large_to_split` | 98,979 | 99,240 | 100,914 |
| Generalise: read unfolded | 177,239 | 99,236 | 100,899 |
| As written: unfold the result | 6,405 | 103,362 | 102,446 |

Two things differ from ProbeD:

- After the first split the goal is small (2,458 to 4,275 nodes) and the
  *hypothesis* `lend book reader today = Call …` is large (about 17,000). Every
  `Finder::new` reads back what each earlier split split, about 92,000 steps for
  this one. A case makes two or three finders, and each reads every copy of the
  equation that later splits refined (up to four, the stale ones too), so 2 to
  12 such reads a case. That is **10.4 of the attempt's 20 million steps**.
- **It would not end at any price.** The call is opaque to `cases` (its
  transaction is sealed; `Sql.Closed.aroundIs` is the documented way in), so
  each `Call o✝ rest✝` is followed by another whose operation is as unknown as
  the first. Cheaper splits make it unroll further and fail later, probably at
  the 64-case limit.

It also makes four attempts of 20 million steps each: the first, one that goes
inside computations, and both again with the partial-unfold step off.

## An ordinary `cases`: `clampBelow` in `examples/accept/cases-bool.sw`

| | Split 1 | Split 2 |
|---|---|---|
| Goal, nodes | 86 | 47 |
| All steps | 7,061 | 5,028 |
| Search: read-backs | 797 (11%) | 353 (7%) |
| Search as written, calls opened around the scrutinee | 3,329 | 986 |
| `by_hypothesis_part` | 920 | 1,858 |

The search's share is small here; it grows with the depth of the chain times
its size, which is why handlers show it.

## Proposals

### 1. The search reads a value once, and only if the answer is used

In `cases.rs`, four parts, each on its own:

- **a. The last resort after the loop.** `Finder::chain` remembers the last
  link that could be one and calls `last_resort_atom` for it once, after the
  loop, where no atom was found (or in the structure pass, which wants only
  this). A few lines.
- **b. What was split, once.** The terms `Finder::new` reads for `known` are kept
  in the `Run`, instead of being read by every finder of every case. What keeps
  one valid:
  - *a rewind*: a level is bound again in the next arm, so a term is found by the
    value it was read from (`Shared::ptr_eq` on the equation's left side, which
    the entry holds alive), not by its level. A value bound again is another one;
  - *a deeper case*: read back at the equation's own level, whose variables are
    all it can mention, and compared by `same_shifted` by the levels bound since;
  - *a substitution* binds a copy, a new value read for itself;
  - *an unknown solved later* would change the reading, so a term that holds one
    isn't kept, nor is a read that failed.
- **c. The survey shares one read.** The read-back of a stuck call contains its
  arguments' read-backs as parts, so a link's term can be taken out of the
  outer one's in place of reading it again. And a chain that doesn't end in a
  recursive type straight after an atom need not be read at all.
- **d. `is_known` stops early.** It compares with terms already read, so it need
  not read more nodes than the largest of them (unless one was too large to
  read, which keeps today's path).

What it should save, from the figures above:

| | Split 1 | Split 2 | Split 3 | Sum |
|---|---|---|---|---|
| Now | 6.99 M | 9.08 M | 2.78 M | 18.85 M |
| a (measured: the whole row, since an atom was found) | 2.72 M | 4.21 M | 1.17 M | 8.10 M |
| c (the survey row, less one read of the goal and all reads under 2,000 nodes) | 2.94 M | 3.04 M | 0.77 M | 6.75 M |
| **Left** | **1.33 M** | **1.83 M** | **0.84 M** | **4.0 M** |

d comes out of split 2's and 3's 0.56 and 0.12 million and isn't counted. b
saves almost nothing here. On ProbeC's first attempt b saves about 10 million
(all but one read of 92,000 for each of the four copies) and a at least 1.1
million of its first split; it still fails, for the reason above.

a alone is exact arithmetic. c is an estimate: "one read of the goal" is taken
as `too_large_to_split`'s cost in the same case (100,000 for split 3, whose own
31,200 is a second read), and small reads as 3% of the row.

So the three decisions would leave about 16 million steps where they now leave
1. **I have not shown that `lendKeepsOneLoanEach` then checks**: further splits
should cost under a million each, but nobody has seen the cases after the
third, and `before` is a `∀` that `cases` may not use.

- **Moves:** no atom, term or acceptance by design: a, c and d give the same
  answers. A `cases` that ran out may now go on: it can prove, or fail with
  `E-CASES` or the case limit in place of the step limit.
- **Risk:** a read-back also computes what the value holds and keeps it. Some
  later reads run under step limits of their own (`as_written::first`,
  `MIXED_NORMAL_STEPS`, `READ_STEPS`) and will pay for work the search did for
  them until now; one that then runs out falls back to the usual test, which
  gives a different helper term and so a different hash. `too_large_to_split`
  reads the whole goal before any of them, which should cover it, but the hash
  snapshots must be checked, all of them. c is the part to review closely: the
  shared term must be the one a separate read would give.
- **Size:** a, b and d about 60 lines; c about 100. Do a first, alone: 43% of the
  three splits for a few lines.

### 2. One unfolded read of the goal and hypotheses per split

`too_large_to_split` reads the goal and every hypothesis unfolded, counts the
nodes and drops the terms; `generalised_read` then reads the same again.
`generalised_read` already takes terms read before (`Read::types`,
`Read::goal`), which `split_ready` passes empty. Hand it those that
`too_large_to_split` made.

- **Saves** at most the row "goal and hypotheses read unfolded": 0.18, 0.23 and
  0.07 million on ProbeD's splits (14%, 13% and 8% of what proposal 1 leaves),
  and 1.58 million over ProbeC's first attempt.
- **Moves:** possibly hashes. A goal of over 4,096 nodes is now read with calls
  kept folded where it can be (`mixed_goal`), and `as_written` then compares by
  conversion; given an exact goal it compares unfolded terms. The two are meant
  to agree, but it is another path. Passing only the hypotheses avoids that:
  that is most of ProbeC's saving and almost none of ProbeD's.
- **Risk:** low for the hypotheses, moderate for the goal. **Size:** about 40
  lines, `cases.rs` and `matching.rs`.

### What is left after both

About 0.8 to 1.6 million steps for a split of a 20,000-node goal: the motive,
the search as written, the arms' goals and one search. It follows the size of
what is still undecided, which shrinks as decisions are fixed. The 20 million
limit needn't move.

### Not proposed, but seen

- An opaque computation taken apart as data without end (ProbeC): stop once a
  `rest✝ …` of an earlier `Call` is about to be split again, and say how to get
  into the transaction.
- Four attempts after a step-limit failure: 80 million steps to report one.

## 1a built: the last resort asked once a chain

Measured on main after batch 47, before and after 1a, on the same library and
the library-loans trial as it is there. The c40034bd84 tree no longer loads: the
compiler now needs `Sql.Meant`, so ProbeD's old figures can't be taken again.
The closest are ProbeD on the current library, whose transaction is now sealed,
and `lendOpenedKeepsOne`, the same rule after
`match Sql.Closed.aroundIs with | Witness closed same => rewrite same then cases`.
The goals are three times larger than ProbeD's were (63,000 to 67,000 nodes).

| | Split | Before | After |
|---|---|---|---|
| `lendOpenedKeepsOne` | 1, the books test | 16,081,899 | 9,272,569 |
| | 2, the readers test | ran out in it | 9,365,643 |
| the same, partly unfolded try | 1, the books test | 10,072,577 | 6,489,275 |
| | 2, the readers test | ran out in it | 6,604,852 |
| | 3, the loans test | | 6,395,497 |
| | 4, the goal's `<= 1` | | 67,015 |
| ProbeD, first try | 1, the goal's `<= 1` | 11,874,392 | 7,193,605 |
| ProbeC, first try | 1, `lend book reader today` | 7,527,098 | 3,490,022 |
| `clampBelow` | 1; 2 | 7,069; 5,047 | the same |

- **`lendOpenedKeepsOne` doesn't check yet.** It gets from one split to all three
  things the handler decides and then the goal's own test, and runs out in
  case 7, 68,000 steps into the case after the loans test.
- **ProbeD on the current library** is still `E-CASES`: its first try splits the
  goal's `<= 1`, not what the handler decides. **ProbeC** still unrolls
  ([continuation-splits.md](continuation-splits.md)): 13 cases in place of 11.
- The survey (1c) is now 80% of each large split: 7.6 of 9.3 million.
- In the last try, "inside computations", ProbeC's first split costs what it did
  (7,527,094): there each call of computation type on the chain is still asked,
  since the answer decides how the chain goes on.
- The trace counts `arithmetic` and the closer by a known value, whose steps have
  limits of their own and aren't taken from the 20 million.

## 1c built (SW-8215): the survey reads only chains that could meet

Not as proposed. No link's term is taken out of another's: every term compared
is still read by itself, and most chains aren't read at all. The survey follows
each chain without reading it, then puts together the chains that are one chain
met again at its inner calls, told by `alike_values`, which compares the values
themselves. Two chains can meet only at the same last value, so chains are read,
in the old order and against the same terms, only where two such families end at
the same value.

Measured on main after batch 50 (which has 1a), one binary with both surveys:

| | Split | Before | After | Survey's reads, before | After |
|---|---|---|---|---|---|
| `lendOpenedKeepsOne` | 1, the books test | 9,273,004 | 1,419,804 | 7,610,803 | none |
| | 2, the readers test | 9,366,098 | 1,573,908 | 7,317,905 | none |
| | 3, the loans test | ran out in it | 1,505,539 | 839,494 | none |
| ProbeD, first try | 1, the goal's `<= 1` | 7,193,895 | 4,798,121 | 5,462,882 | 3,305,629 |
| ProbeC, first try | 1, `lend book reader today` | 3,490,224 | 1,458,306 | 2,032,315 | none |
| `clampBelow` | 1; 2 | 7,069; 5,047 | 6,454; 4,820 | 486; 159 | none |

- **ProbeD keeps 60% of its survey reads.** Its chain is met twice in values
  computed apart, which `alike_values` doesn't see as one, so both are read.
- **`lendOpenedKeepsOne` still doesn't check**: 30 cases in its first try in place
  of 3, then the limit. Plain `cases` can't close the case where the handler
  refuses: that needs `before: library.OneLoanEach` applied to `book`.
- **With `cases then byFacts` in its place** no refusal is left as an open case,
  and the first try goes straight down: 11 splits of 1.5 to 2 million steps each,
  then the limit in case 14, so whether the last cases close isn't known. About
  0.5 million of the first split is `byFacts`, the rest read-backs and checks of
  the 67,000-node goal. The survey still reads in one split, 425,921 steps
  where the new loan's `id` is worked out.
- **ProbeD** stops where it did, at `False = True` with its transaction sealed.
- **Checked:** both surveys side by side on every `cases` of 127 accepted examples
  and 79 std files, 21,195 surveys, the same answer each time (186 found a value to
  split); every hash of the library, the examples and the projects unchanged.

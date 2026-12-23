# The Lean side of the general benchmark set (SW-7557)

**Review, 23 December 2026.** Is each of the sixteen Lean programs one a competent Lean 4
programmer would let stand for Lean? Judged by reading both sides, the generated C and the source
of the installed Lean (4.34.1), and by timing Lean against Lean. No timing of Stitchwort was made
or read.

**Verdict.** Yes for all sixteen, after two changes. `nqueens` rebuilt a constant list at every
node of its search, and `bigfact` did different work on the two sides, so I changed both of its
programs. A third finding became a row of its own: `pipeline` on arrays, which a Lean programmer
would likely write, is faster than on lists, but ours uses lists, so by the fairness rule it is a
second row outside the means (`pipeline-array`). All labels are right. In the older set,
`spectral-norm`'s Lean program is held back about five times by one library call and has a natural
fix (below); I did not change it.

Counts are millions of instructions and cycles, least of three runs at the size named, start-up
included (68 M instructions, 26 M cycles). The machine was busy, so read cycles as rough.

| Program | Fair? | Changed | Lean before | Lean after |
|---|---|---|---:|---:|
| countdown | yes | | | |
| collatz | yes | | | |
| fannkuch | yes | | | |
| n-body | yes | | | |
| deriv | yes, Lean's own file | | | |
| unionfind | yes, Lean's own file | | | |
| nqueens | yes, as a mixed row | list of columns made once (Lean) | n = 12: 3,144 / 823 | 2,264 / 657 |
| k-nucleotide, and `-hash` | yes | | | |
| logsum | yes | | | |
| pipeline | yes, list against list | new row `pipeline-array` | 1,000,000 numbers, lists: 7,421 / 3,035 | arrays: 5,975 / 1,949 |
| validate | yes | | | |
| stream-take | yes, the loosest pair | | | |
| bigfact | was not; now yes | both sides split the number the same way | 100,000!: 1,633 / 338 | 913 / 202 |
| generic | yes | | | |
| buyers | yes | | | |
| interp | yes | | | |

## Checks made on all of them

- **One owner.** `dbgTraceIfShared` before each update of an array, map or growing string in
  fannkuch, n-body, generic, k-nucleotide, logsum, validate and buyers, at small sizes. It fired
  only where a copy is meant (fannkuch's first flip of each permutation, 4,320 times at n = 7) and
  once at the start of n-body and of k-nucleotide. The calls were in scratch copies.
- **Monads and type classes.** `countdown`'s `StateM` compiles to a loop of three `Nat`
  operations and `validate`'s `Except` to plain functions with constant errors. `generic`'s
  `power` and `polyMul` are specialised at all three instances.
- **No** `unsafe`, `uget`, `@[inline]`, `@[specialize]` or fixed-width stand-in for `Nat` in the
  files we wrote. (`n-body` rounds its output through `UInt64`, once a printed number.)

## Program by program

**countdown** (E/E). Nothing to improve; the fuel is on both sides.

**collatz** (P/P). A fold over `List.range'` instead of `for` took 5% more instructions.

**fannkuch** (P/P). The file's comment says that `while` loops took 2.3 times the cycles; I didn't
repeat that. The rotation returns an `Option` where ours calls `visit` back, a small allocation a
permutation that Lean's lack of cross-function tail calls makes sensible.

**n-body** (P/P). Each body is a heap object with unboxed floats, and a changed body is a new
object, as in ours. Changing it through `Array.modify` took 23% more instructions. A flat
`FloatArray` would avoid the objects, but it is another data structure and I did not time it.

**deriv**, **unionfind** (P/P, E/E). Compared with the files at the commit they name: identical
below the added comment. `deriv` counts nodes in a `UInt32` and ours in a `Nat`, which is
negligible.

**nqueens** (E/P, mixed). `List.range size` was evaluated at each node, where ours passes one list
down. Passing it down, as ours does, is the change. Filtering before `flatMap` saves a further
7% of instructions at n = 11, under the bar.

**k-nucleotide** (L/L). Doubt (d) holds both ways: on the tree, `alter` took 61% more
instructions than `getD` then `insert`; on the hash map the two are within 7% in instructions and
1% in cycles. Walking a `String.Slice` with `take` and `drop` took 16% more instructions than
cutting by position. In `-hash` the ordering work is only a sort of 4 and 16 keys.

**logsum** (L/L). `alter` is right here: `getD` then `insert` took 3% more instructions, and `splitOn`
22% more. The hash over the report is 6% of the instructions, so the
second, `UInt64` row the proposal planned would show little and I would not build it.

**pipeline** (L/L). With arrays throughout and `Array.qsort`, 19% fewer instructions and about a
third fewer cycles. `Array.mergeSort`, the same algorithm as the list sort, takes 12% *more*
instructions but a quarter fewer cycles. Neither can replace the list program without breaking "the
same kind of data structure", so the array one is the row `pipeline-array`. Read the list row as
"lists against lists" and the array row as "what a Lean user would get".

**validate** (E/E). The loop's four `let mut` variables travel in tuples made each time round. A
recursion with a record, the shape of ours, takes 4% fewer instructions, so the more usual `for`
stays.

**stream-take** (L/L). Doubt (b): I would keep the label. Both sides are a pure, unbounded sequence
that holds no values, mapped and folded once by the library. They differ in how: ours makes a cell
and a closure per value, Lean's is inlined into a loop. That is a difference between two libraries,
which is what L/L compares. The proposal's reason for doubt was wrong: the re-walk in doubling
blocks belongs to `tail`, and `fold` reads each value once. Choosing inside the fold, as ours must,
costs Lean the same as its `filter`.

**bigfact** (P/P). Doubt (a). Ours printed the whole number and Lean split it. Lean's `toString`
does divide by ten once per digit above 64 bits (`Nat.reprFast` in `Init/Data/Repr.lean`): at
25,000! it took 45 times the instructions of splitting. So both sides now split: square 10^18
until it passes the number, split at each of those powers from the largest down, and print the
parts of at most 18 digits. This is also better Lean than before, which worked out a power of ten
again at every split and went down to single digits. The program now measures multiplication,
division and remainder, not printing. An earlier try sized the split with `log2`; std's
`Nat.log2` takes a step per bit, each a division of the whole number, and did not finish 400,000!
in a minute, so ours needed the version without it.

**generic** (P/P). Doubt (c). Rewriting `polyMul` with `for x in p` or the newer `0...n` ranges
moved instructions by under 2%. Holding the players in an array and using `Array.qsort` takes 19%
fewer instructions for the whole program; with `Array.mergeSort`, 17% more. Ours sorts a list, so I
left the list. The row is about interfaces, and I don't think the sort earns a second row. One
difference runs against ours: it reads `p[i]` inside the inner loop, where Lean reads it once per
row.

**buyers** (L/L). Doubt (c). Adding up with `getD` and `insert` instead of `mergeWith` takes 18%
fewer instructions but only 6 to 9% fewer cycles, and it writes out by hand what the library has a
function for, on a row that compares libraries. I left it. Walking an array of prices instead of a
list made no difference. The libraries' merges are alike where it matters: Lean's inserts the
second map's entries one by one, and so does ours when one map is much smaller than the other
(`Map.Raw.unionWith`), as here for all but the first few buyers.

**interp** (E/E). Doubts (c) and (f). Parsing is under 1% of the instructions (the same programs
parsed but not evaluated), so the choice of `Std.Internal.Parsec` cannot matter to the figure; it is
a fair pick, being what ships. Binding arguments without the intermediate `zip` saves 5%, and
collecting them in an array costs 4%. Evaluation is `Except` over `Std.TreeMap.Raw`, the form of
the tree a type can hold itself inside, and matches ours.

## `spectral-norm`, in the older set

Doubt (e) is right. `Nat.toFloat` is `Float.ofNat`, which goes through
`OfScientific.ofScientific` (`Init/Data/OfScientific.lean`), the general decimal conversion, for
every matrix entry. Writing `.toUInt64.toFloat` instead gives the same output and, at N = 300,
takes 854 M instructions against 4,424 M and 152 M cycles against 672 M. It is natural Lean, one
word, and safe here because every entry's denominator is far below 2^64. It is a conversion, not
fixed-width arithmetic standing in for `Nat`. I'd make the change; it alters the history of the
wide set, so it is reported and not made.

## Not checked

- Python's or anyone else's digit sum for `bigfact`; the two sides agree with each other and with
  `expected.txt`.
- `unionfind`'s ownership, since the file is Lean's and stays as it is.
- The Lean reference's web pages the files cite: I read the installed source instead.
- Memory, except in passing: `pipeline` uses 104 MB on lists and 43 MB on arrays at 1,000,000.

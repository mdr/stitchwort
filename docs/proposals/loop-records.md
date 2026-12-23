# A loop's record carried as its fields (SW-7484)

22 December 2026, Opus. The smallest first version (section 7) is built
(23 December 2026); section 8 says how it differs from the design and what it
gives. It is stage A of
[natural-code-fast.md](natural-code-fast.md), whose section "Stage A's count"
says where such loops are. **[measured]** is instructions on Speedwell with
`main` at `fa5197f6dc`, the ordinary build, least of two runs, output checked.

## 1. The change

memory-game's loop today, and what the pass makes of it:

    iterate(left, game, …) = match left
      Zero => game
      Succ left => match game { turn, last, lastSeen } =>
        let number = nextAfter(…, game)
        iterate(left, { turn + 1, number, lastSeen.set last turn }, …)

    iterate.fields(left, turn, last, lastSeen, …) = match left
      Zero => { turn, last, lastSeen }
      Succ left =>
        let number = nextAfter.fields(…, turn, last, lastSeen)
        iterate.fields(left, turn + 1, number, lastSeen.set last turn, …)

| memory-game, by hand | G | |
|---|---:|---:|
| today | 12.95 | |
| the loop and its helper take fields (`mg-fields.sw`) | 10.24 | −21% |
| and the helper is written in the loop (`mg-fields-inlined.sw`) | 8.27 | −36% |
| the plain twin | 8.14 | −37% |

[All measured; [probes](../reviews/SW-7484-probes).] The middle row shows that
fields aren't free to pass: a value is three words, so five of them overflow the
registers. So the helper's copy must be inlined where it has one caller.
On disk, the same change to the checksum's pair gives 27.87 to 26.41 G, −5.2%
[measured, SW-7482's `disk-f1.sw`].

## 2. When it applies

A parameter `p` of a function `g` that calls itself, where:

1. `p`'s type has one constructor, with 1 to 8 runtime fields.
2. In each call of `g` in its own body, the argument for `p` is that constructor,
   `p` unchanged, or a `let`, `if` or `match` whose every end is one of these. At least
   one is the constructor.
3. Every other read of `p` is one of:
   - a match on it;
   - an end of the body, which returns it: the record is built there, once a run;
   - an argument to a function that doesn't recurse and itself only takes that
     parameter apart (or passes it to another such, up to three deep): that
     function gets a copy taking fields.

Anything else refuses: `p` stored in a cell, captured, given to a function value,
or passed to any other function. Rebuilding it there could cost a cell a turn that
isn't paid today, so the first version never does. An end that returns `p` runs
once, and replaces a cell that is built today.

For an argument with branches, each branch must give all the fields. The call
moves into the branches if it is small (the optimiser's `PUSH_SIZE`); otherwise the
loop is left alone.

**Calls from outside.** `g(…, C(a, b), …)` becomes `g.fields(…, a, b, …)`. Any
other argument is matched first: `match r { C(a, b) => g.fields(…, a, b, …) }`,
which enters no frame. `g` stays for uses as a function value, and is pruned if
there are none.

**Arrays in fields.** Each field's last use is now visible by itself, so an update
in place stays in place. If the caller keeps the record, its array is shared at
entry and copied at the first write, as today.

## 3. Where it goes

A pass of its own (`crates/rt/src/loop_records.rs`), between `opt::optimize` and
`direct::apply`:

- *After* the optimiser: `Nat.iterate` and `List.foldLeft` have their function
  inlined by then, so the match and the new record are in one body.
- *Before* `share_closed_data`, which would turn a starting record of constants
  into a global, and before `trmc`, `dead_params` and `reuse`, which then see
  ordinary parameters.
- Not in the specialiser. It copies for *known* arguments, one copy for each
  shape at each call, and refuses a parameter that changes from turn to turn
  (Lean's rule, `fixed`). Here the parameter always changes and one copy serves
  every call.

`Partial` loops become ordinary recursion only in `direct`, so the first version
doesn't reach them.

## 4. Nested records, and results

- **Nested** (`Probe` of two `Coords`): the same pass run again on its own output,
  since a field is then a parameter. Two rounds, and the 8-field bound counts all
  fields of the outermost record. Left out of the first version; 2021-17 is the
  one day in the count's table that would use it.
- **Results as fields:** left out. A loop's result is built once a run. It would
  matter for a helper that returns a record every turn, as in 2020-11 and 2021-11,
  which take few turns.

## 5. Code growth

One copy for each loop and one for each helper, never a copy of a copy except the
second round's. The original usually goes. The bound is `reuse`'s: 256 copies, and
a quarter of the program's nodes or 2,000. `tools/fmt` is the program to watch: 36
parameters of one type, but rule 3 should refuse nearly all of them.

## 6. Agreement

The machine and native code run the same IR, so they agree by construction.

| | Changes? |
|---|---|
| Results, messages, content hashes, proofs | no: the pass works on lowered code only |
| Steps (a frame entered is a step) | the same, one for one; fewer by one a turn where a helper is inlined |
| Frames | the same, or fewer where a helper is inlined |
| Cells allocated | fewer; never more, by rule 3 |
| Peak registers in a frame | up to 7 more a loop |

D3447 allows this. A program at its step limit may get further, never less far.

Tests: `agrees`, `same_trace` and `every_limit_agrees` in `crates/native/tests`,
each on a new program for each rule in section 2 (an argument with branches, a
returned record, a helper, a shared array, each refusal); and the copy-model
check, `copy_model_charges_match_machine_copies`, since an array moves from a
record's field to an argument. I didn't look for tests that pin step or
allocation counts; the lane should.

## 7. The smallest first version

Sections 2 and 3, no nesting, no results, self-recursion only.

- **Gives:** memory-game −36% and disk −5% [both measured by hand; a pass may get
  less]. Without inlining the helper, memory-game gets −21%, barely over the stop
  line, so the inlining is part of this version. Ten of the 89 days have a loop
  that meets the rules (2018-06, 2020-12, 2020-15, 2021-17, 2024-09, 2025-06,
  2026-06, 2026-07, 2026-09, 2026-10), read from the count and the optimised code,
  not tried. Apart from the two benchmarks none is known to gain over 5%;
  2021-17 might.
- **Stop line:** memory-game under 20%, or any of the fifteen more than 1% worse.
- **Cost:** one Opus lane [estimated].
- **Main risk:** wide records. Eight fields are 24 words moved every turn, so a
  loop that changes one field of eight may lose. Measure a synthetic one at 3, 5
  and 8 fields first, and set the bound from that.

**My recommendation: build this version and stop there.** The count passed
narrowly: 15 days where the line is 14.8, and disk at 5.2% where it is 5%. The
case is memory-game, and that keeping a loop's state in a record would cost
almost nothing, not a broad speed-up.

## 8. As built (23 December 2026)

`crates/rt/src/loop_records.rs`, with `STITCHWORT_LOOP_RECORDS=0` to turn it off.

### How wide

Loops of 20 million turns, by hand, instructions a turn, record / fields
[measured; `wide.py` and `wide2.py` in the probes]:

| | 3 fields | 5 | 8 | 3, clang | 5 | 8 |
|---|---:|---:|---:|---:|---:|---:|
| one field changes | 112 / 50 | 139 / 51 | 176 / 51 | 59 / 31 | 73 / 31 | 104 / 31 |
| every field changes | 117 / 66 | 148 / 78 | 187 / 96 | 66 / 40 | 80 / 45 | 110 / 52 |
| one changes, one turn in 16 | 127 / 114 | 129 / 114 | 131 / 113 | 75 / 70 | 76 / 70 | 78 / 70 |
| all passed to a called helper, twice a turn | 646 / 601 | 672 / 613 | 713 / 633 | 436 / 435 | 442 / 443 | 464 / 451 |

Fields never cost more on the ordinary build, and at most 1.2% more through clang
(the helper with 2 fields). So the bound is 8, the widest measured, and there was
no width at which to refuse.

### How many parameters

SW-7491 found a helper of 13 parameters some 60 cycles a turn dearer than one of 11.
The bound of 8 is on the record's fields, so a copy can have more parameters than
that in all. Loops and called helpers whose copy has 9 to 16, cycles a turn, record /
fields [measured, least of 3 rounds on a quiet machine; `params.py` in the probes]:

| the copy's parameters | 9 | 11 | 12 | 13 | 16 |
|---|---:|---:|---:|---:|---:|
| loop, 3 fields | 24 / 14 | 27 / 18 | 30 / 20 | 30 / 22 | 37 / 27 |
| loop, 8 fields | 32 / 7 | 36 / 9 | 38 / 11 | 41 / 12 | 46 / 17 |
| helper called twice a turn, 3 fields | 79 / 74 | 83 / 78 | 84 / 80 | 86 / 82 | 91 / 87 |
| the same, 8 fields | 78 / 55 | 93 / 72 | 95 / 72 | 96 / 74 | 100 / 78 |
| the same, 3 fields, adding up every number | 102 / 98 | 120 / 115 | 205 / 190 | 219 / 204 | 263 / 248 |

The copy wins at every width, so there is no bound on the total. The last row does
jump by 80 cycles, but at the same program with the pass on and off, where the helper
has 12 and 10 parameters: it comes with the ninth number added up, not with a number of
parameters. Why, I didn't look into. Above 16 nothing was measured. The widest copy
in memory-game, disk and the days of section 7 has 6.

### Changes to the design

- **Only tail calls.** Section 2 allowed any call of itself. The first turn stays
  in the original (next point), so a loop that isn't a tail call would take one
  frame more. Such loops would save about 19% by hand; they are left alone.
- **No match at the entry.** A call with a record built elsewhere calls the
  original, whose first turn takes it apart and goes on in the copy. A loop of no
  turns then builds nothing it didn't before. So does a call with a record of
  constants, which is shared for the whole run.
- **"Rebuilt only on some paths"** is carried where the other paths pass the record
  on unchanged, which gained too (the table's third row), and refused where one
  gets it from anywhere else.
- **A helper is inlined unless it takes apart a record inside a record.** 2021-17's
  `past` inlined made the program run 14% more [measured]. The likely reason, from
  reading the code and not checked further: in its own body such a field is
  borrowed, in the loop's it is counted on every read.
- **Reuse tokens.** The copy builds a record at its end, so `reuse` handed it the
  emptied cell of every list element it walked, which left disk with 0.7% of its 5%.
  The copy's own next turn now takes only the token the loop was entered with
  (`Compiler::claim_for_call`).

### Results

Instructions, pass off / on, the same compiler [measured: least of 5 interleaved
runs on a quiet machine; the days other than 2021-17 least of 2]:

| | ordinary build | | `--optimize` | |
|---|---:|---:|---:|---:|
| memory-game (cycles −14%, −16%) | 12.41 / 7.52 G | −39.4% | 9.24 / 4.82 G | −47.9% |
| disk (cycles −3%, −2%) | 27.23 / 25.88 G | −5.0% | 21.65 / 20.36 G | −5.9% |
| the other eight of the core ten, const-fold, rbmap | | 0.0% | | 0.0% |
| 2018-06 | 10.37 / 9.74 G | −6.1% | | |
| 2024-09 | 0.482 / 0.467 G | −3.1% | | |
| 2021-17 | 0.711 / 0.708 G | −0.5% | 0.609 / 0.613 G | +0.7% |
| 2020-12, 2025-06, 2026-06, 2026-07, 2026-09, 2026-10 | | −0.5 to 0.0% | | |

- **2021-17 was estimated at 7 to 21% and gives 0.5%.** The estimate priced each
  cell at memory-game's 132 instructions. In the optimised code its two inner records
  are still built every turn, and `past` and `fallen` are still called, with one
  argument more. That these eat the gain is likely, not measured.
- **memory-game** is at 61% of its former instructions; the hand-written plain twin
  was at 63%, on the `main` of section 1.
- **Code size and compile time:** the formatter, the largest program, grows by 32
  bytes in 88 MB; lowering took 0.48 to 0.52 s without the pass and 0.52 to 0.54 s
  with it, two builds each.

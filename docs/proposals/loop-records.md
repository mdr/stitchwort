# A loop's record carried as its fields (SW-7484)

22 December 2026, Opus. A design; nothing here is built. It is stage A of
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

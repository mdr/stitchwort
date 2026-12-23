# Review of SW-7484: a loop's record carried as its fields

Opus, 23 Dec 2026. Branch `lane/SW-7484` with `main` merged in (751fb696ce).
The pass is `crates/rt/src/loop_records.rs`.

**Verdict: merge after fixes.** Finding 1 stops ordinary programs from
running, and must be fixed first. Finding 2 is a wrong name in a message. I
found no wrong answer and no write over live memory.

## Findings

### 1. High: a valid program no longer runs

```
def next (game: Game) (low: Nat) (high: Nat): Nat := match game with …

def play: (left: Nat) → List Nat → Game → Game
  | Zero, bids, game => game
  | Succ left, bids, game => match game with
    | { turn, last, score } =>
      let number := next game (bids.sum + left) ((turn + left) % 100)
      play left bids { turn = turn + 1, last = number, score = score + number }
```

`run` and `build` stop with "internal error: the program isn't well formed after
loops: Probe.play[fields]: v6 is bound again while it's in scope". With
`STITCHWORT_LOOP_RECORDS=0` it prints 158.

- **When:** a helper is written in place of its one call, two of its arguments
  are computed, and one after the first binds a variable of its own. `%` of a
  sum does, so this is everyday code.
- **Why:** `Copier::call` copies all the arguments first, each from the same free
  slot, and only then takes slots for the `let`s it puts them in. The second
  argument's own variable gets the first `let`'s slot, which is in scope and
  read later.
- **Not a wrong answer:** a slot is a register, so the bytecode would overwrite
  the first argument, but `Program::validate` refuses the program first. In a
  frame of over 100 slots `slots::apply` renumbers by scope before that, and the
  program comes out right.
- **Fix, tried:** copy each argument just before taking its slot.

  ```rust
  let Some(body) = inline.get(&g) else {
      return Expr::Call(g, self.all(args));
  };
  …
  for (p, arg) in args.iter().enumerate() {
      let arg = self.expr(arg);
      let value = if trivial(&arg) { …
  ```

  I ran everything below with it as well, then took it out: it isn't on the
  branch.
- **Tests, red until it's fixed:**
  `a_helper_is_written_in_with_arguments_that_bind_variables` (rt) and
  `a_helper_with_computed_arguments_is_written_in_place` (native).

### 2. Medium: a message names a function nobody wrote

A program that recurses too deeply through a carried loop says "the recursion
was deepest in `Probe.down` …, `Probe.step[fields]`"; without the pass,
`Probe.step`. `source_name` (`crates/rt/src/shared.rs`) keeps a bracketed mark
that isn't a number. It already did for `[sum]` and `[cells]`, but the design
says messages don't change. The tests can't see it: `ended`
(`crates/native/tests/it/common/mod.rs`) turns every depth error into one text,
and I added none. Profiles have a `source_name` of their own, which drops every
mark.

```
def down: (n: Nat) → Nat → Nat
  | Zero, x => x
  | Succ n, x =>
    if x % 7 == 3 then (step n 2 { sum = x, at = 1 }).sum + 1
    else if x % 5 == 1 then (step n 1 { sum = x + 2, at = 5 }).sum * 2
    else (step n 3 { sum = x + 1, at = 2 }).sum + 1

def step: (n: Nat) → (left: Nat) → State → State
  | n, Zero, s => s
  | n, Succ left, s => match s with
    | { sum, at } => if left == 0 then step n left { sum = down n at, at = sum }
      else step n left { sum = (sum + at) % 1000, at = at + 1 }
```

with `main` printing `down 3000000 1`.

### 3. Low: "never more" is true of records built, not of cells made

A cell taken apart before the call used to be refilled by the record built
there. Now it has to be passed to the copy as a token, and it isn't if something
of its size may be built later, even on another branch (`Compiler::reserved`).
So a run can make a cell more each time it enters a loop: 125 against 121 for a
two-field record in a function whose handler's `Call` node has two fields too.
The module comment should say "records", not imply cells.

### 4. Low: the caps stop the copies, not the search

Once 256 copies are made, or the growth is spent, `consider` still reads every
other loop and searches the call graph for each helper, which is quadratic when
helpers reach each other. 8,000 loops, each with a helper that reaches all later
ones: 0.41 s; 4,000: 0.11 s; 1,000: 0.008 s. No real program is near this.

## What holds

1. **Meaning.** Every read of the record is one that the copy can do from the
   fields, or refuses the loop: the record in another argument, stored,
   captured, given back by a helper, or passed twice to one call. Moving a call
   into its argument's branches needs the other arguments to be variables or
   `Nat` arithmetic, so nothing is evaluated twice or in another order. Written-in
   helpers' arguments keep their order.
2. **Refusals** stand on what the code tests. The `partial` guard does nothing I
   could find: with it removed every test passes, since a partial function calls
   itself by a request, not by a `Call`. It is worth keeping as a statement of
   intent.
3. **Tokens.** A claimed token leaves the list, so it can't be used twice. The
   loop's own turn passes on only the token it was entered with, of the size its
   copy takes; `tokens.rs` checks each such call again when it compiles, and
   refuses one that doesn't pass a token of that size.
4. **Limits.** The copy takes the steps and frames the original did, fewer by the
   helpers written in. A frame doesn't get wider in the case I feared: at 100 to
   124 variables and 8 fields the copy has one slot fewer than the loop, and costs
   at most 0.4% more instructions.
5. **Growth.** The caps hold: 256 copies in a large program, 2,000 nodes in a
   small one, three helpers deep. Lowering 1,000 carried loops takes 38 to 40 ms
   with the pass and 37 to 38 without.
6. **Caches.** No version to bump. The check and test caches are keyed by a hash
   of `crates/rt`'s source. The encoded program's format is the same, and the
   copies are known by their names, which it keeps.

## What I ran

- **On the branch as it is:** the `loop_records`, `tokens`, `cell_cache` and
  `reuse` tests before I added any, 37 of 37. With mine, 27 of 29 `loop_records`
  tests: the two red ones are finding 1's.
- **With finding 1's fix:** all `loop_records` tests of both packages.
- **By hand:** 13 programs, each with the pass on and off, natively and on the
  machine, and on the reference evaluator: helpers' arguments, one-field and
  erased fields, a field that calls the old one, two records that change places,
  the same record twice, mutual recursion, `{Partial}` code, `Fail`, a handler
  that resumes twice and one that carries a state, records of functions, shared
  arrays, records in records, loops in loops. Nine also through clang
  (`--optimize`), and eight generated ones. Three more, for depth messages and
  cells, without the reference evaluator. With the fix, only finding 2's message
  differs.
- **`dev/fuzz-loop-records.py`** (new): random programs of five loops each,
  about 1.2 s a program for four runs. On the branch as it is, 5 of the last 250
  programs fail, all with finding 1; some 500 from earlier versions of it found nothing, because
  helpers seldom had two computed arguments until I made that common. With the
  fix those 5 agree, and so did 198 of its latest version and 397 of an
  earlier one.
- **`generated_loops_agree`** (new, ignored; it reads the folder that script
  fills): 8 programs under 14 limits each, with the fix. The same output and stops
  on the machine and natively, no cell leaked, and no more steps, frames or
  copies of arrays with the pass on.

## Faults

Planted one at a time, with finding 1's fix in, against the `loop_records` tests
of both packages. "New" tests are this review's.

| Fault | Caught by |
|---|---|
| A. The record may be in another argument of the loop's call | `a_stored_record_is_refused`, `a_captured_record_is_refused`; new `records_that_change_places_are_the_same` |
| B. Functions of partial code may be copied | nothing: see "Refusals" |
| C. A helper two loops share is copied for each | new `two_loops_share_a_helper` only |
| D. A helper may give the record back (two guards, both removed) | new `a_helper_that_returns_the_record_is_refused`, the only test I ran for it |
| E. A written-in helper's `let`s in reverse order | new `a_helper_written_in_place_computes_its_arguments_in_order` only |
| F. A helper may recurse or reach the loop | `a_record_passed_on_whole_is_refused`; new `a_helper_that_reaches_the_loop_is_refused` |
| G. No cap on the number of copies | new `copies_stop_at_the_most_for_a_program` only |
| H. A record of constants enters the copy | `a_constant_start_is_not_built_again` |

## Not checked

- The gains in the design's section 8: I measured no benchmark or AoC day.
- Loops of `Files` or `Fail` code beyond one failing program, and JavaScript.
- Peak memory, except that native runs free every cell under each limit tried.
- Whether `takes_fields_apart` is the right rule for 2021 day 17.

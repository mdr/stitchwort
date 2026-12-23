# Review of SW-7490: two-way switches and known reuse tokens

Opus, 23 Dec 2026. Branch `lane/SW-7490` at 3828c6f509, against `main`.

**Verdict: merge.** Two low findings, neither needed first.

## What I found by reading

No path writes over a live or wrongly sized cell.

1. **Making a token.** `unpack` (`crates/native/src/n1.rs`) calls `fitted` before
   it tests the count, so both branches have a cell of the named size. The
   unique branch puts it in the token, with that size as its length word; the
   shared branch writes `Erased`. `sw_drop_reuse` (`crates/rt/src/native_abi.rs`)
   tests the size and both counts, else gives `Erased`. A copy's last parameter
   is covered by point 3. Traced code (`trace_refcounts`) unpacks in the runtime
   without `fitted`, but its `CtorReuse` always goes to the runtime, which tests.
2. **Between making and use.** Another reference needs an instruction that reads
   the register, and any such instruction makes `known` forget it. The bytecode
   compiler never emits one: a token is in a temporary or a copy's last
   parameter, which the IR can't name (`Checker::forbid`,
   `crates/rt/src/validate.rs`). Native frames are never copied: a resumption
   holds values, so one used twice can't hold a token. A copy's token is never
   borrowed (`Fixed::Last`, `crates/rt/src/borrow.rs`). An error exit only drops
   it.
3. **Calls of copies.** Validation refuses a copy named by any expression, so
   there is no function value or partial application of one; it has no adapter
   for `Apply` either (`n1.rs`, `adapters`). Only `claim_for_call`
   (`crates/rt/src/code.rs`) makes such a call: a held token of the copy's size,
   last, marked `MOVE`. The borrow rewrite leaves that operand alone.
   Validation also ties the size listed for a copy to the copy's own. A self
   tail call is checked like any other, so the state at the loop's top holds.
4. **The dataflow.** Every jump is forward, so each instruction's state is
   complete when it is visited. `meet` drops a register that either side lacks.
   `touched` has no wildcard, so a new instruction won't compile until it says
   what it touches (`step` and `successors` do have one: a new branching
   instruction must be added to `successors`, as before this branch). Code in
   parts keeps its registers in the file, and the analysis covers the whole body.
5. **The compile error isn't reachable for a valid program,** from points 3 and
   4: tokens are restored after each branch to those held before it, and
   temporaries in scope aren't reused, so where paths join each has the token
   or has used it up (`Empty`).
6. **The machine.** The size given to `DropReuse` changes nothing when it
   matches. When it doesn't, the cell was never refilled before either
   (`CtorReuse` tested its length): it is now freed at once, not later. Results,
   steps, frames and allocation counts are the same.
7. **Caches.** Bytecode isn't written to disk (`codec.rs` and `linked.rs` hold the
   IR and an outline), so no version changes. Machine code is kept under
   fingerprints of the source, and a runtime library from another build is
   refused (`is_current`, `crates/cli/src/build.rs`), which covers
   `sw_drop_reuse`'s new parameter.
8. **The switch.** Tag 0, then 1, then the same trap block as the jump table's
   default. The C back end writes both branches as `if`, from the same IR.

## Findings

None high or medium.

- **Low: `known` is quadratic in dropped registers.** `step` records every
  `Drop` as `Empty`, token or not, and the map is copied at each instruction. A
  synthetic body of 20,000 instructions, half of them drops of different
  registers, takes 0.36 s, and 40,000 take 1.4 s. I found no real program that
  does this: a list of 4,000 matches (20,002 instructions) compiled no slower
  than on `main`. Recording a `Drop` only of a register already followed would
  avoid most of it; moving the map to a sole successor would avoid the rest.
- **Low: the module doc of `tokens.rs`** says `Unpack` always fits the cell. Traced
  code doesn't; say that it never relies on a known token.

## Runs

Release builds, in a worktree of my own.

- 11 of the branch's and `main`'s tests (the four in `tokens.rs`, five in
  `cell_cache.rs`, two in `it/reuse.rs`): pass, also with
  `STITCHWORT_NATIVE_PARTS=3`.
- Three programs of mine: tokens across nested matches, with constructors of two
  and three fields in the two arms; shared cells and maps rebuilt while still
  held; a rebuild inside a handler that resumes twice. The same output on the
  machine, native, native in parts of 3, and `--optimize`; the same allocation
  trace on the machine and native, with nothing leaked.
- Smaller versions of the first and third at every step limit (to 54 and 53) and
  every frame limit (to 7 and 9): native stops where the machine does, and frees
  everything.
- 20 benchmark programs build with `--native`, so none is refused; the other
  three don't check or have no `main`. rbmap, mapops and const-fold, on
  small inputs, print the same on the machine, native and `--optimize`.

## Planted faults

None is one of the lane's. Each was undone, and the tests pass again after.

| Fault | Caught by |
|---|---|
| A known token's register isn't emptied after use | both `it/reuse.rs` tests (abort); in parts of 3, five of the 11 tests |
| A known token isn't tested for being empty | five tests (crash) |
| `sw_drop_reuse` leaves the old fields in the cell | two of the branch's tests, and `map_paths_reuse_their_nodes` |
| `unpack` keeps the cell it was given, not the fitted one | `a_token_is_a_cell_of_its_size_nothing_else_has`, `a_cell_of_another_size_is_taken_apart_safely` |
| `meet` keeps a token only one path has | `a_token_is_known_only_on_every_path` only |
| A known token of any size will do | two `tokens.rs` tests only |

The last two are caught only by unit tests, as expected: the bytecode compiler
never emits code that would show them.

## Not checked

Speed; x86-64; limits under `--optimize`; a `value-census` build; large
projects (tools/fmt, the roguelike, AoC), left to the rolling check.

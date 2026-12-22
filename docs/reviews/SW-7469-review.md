# Review of SW-7469: `build --optimize` through clang

22 December 2026, Opus. Reviewed at d5a0eafb6c, on Speedwell (Apple M1 Pro).
"Run" means I ran it; "read" means I only read the code.

## Verdict: merge after fixes

I found no program that gives a wrong answer today. I did find two places
where the translation is wrong for IR that our code generator doesn't build
yet, and the tests miss half of the wrong translations I planted. Fix 1 to 3
before merging; 4 to 7 can follow.

## Findings

### To fix before merging

**1. The slot analysis misses reads through an address laid out after its use
(silent).** `slots.rs:97-100` says an address whose definition comes later in
the layout "isn't found, which is safe". It isn't safe. `find_addresses` makes
one pass, so such an `iadd` is left out of `addresses`. Then `step`
(`slots.rs:218`) asks `moved` again, now with the full map, gets `Some`, and
treats the address as followed. Reads through it are then neither checked nor
counted as a leak, and the slot isn't marked.
- Run: a test with the blocks in that order fails (`review-tests.patch`,
  `review_an_address_laid_out_after_its_use`).
- Not reached today: I made this case panic, and all nine `optimize::` tests
  passed.
- Fix: at line 218, ask whether the instruction's result is in `addresses`.
  Otherwise it falls through to `loose`, which is the safe answer the comment
  promises.

**2. A step count read before a call can come back as the count after it
(silent).** `GetPinnedReg` is written `v = sw_pinned` (`c_backend.rs:809`).
clang believes a call preserves x21, so it may leave `v` in x21 across a call
of a body, which changes x21.
- Run: a function that reads the counter, calls a body that takes one step,
  and returns what it read gives 99 instead of 100, with clang 21.1.8 at
  `-O1`.
- Not reached today (read): the only such value n1 keeps across a call is the
  trampoline's `host`, and the trampoline writes x21 in between, which forces a
  copy. The disassembly of `_sw_cross_enter` shows it.
- Fix: follow the read with `__asm__("" : "+r"(v));`. Run: that gives 100 at
  `-O1` and `-O2`. It adds no instruction of its own, but measure one program,
  as each step reads the counter.

**3. The tests miss many wrong translations.** See the table below. The
`optimize::` programs never reach a signed comparison, though `Int`'s `<` and
`≤` compile to one (`n1.rs:3053`). A test that compares the two compilers one
instruction at a time caught every wrong value I planted, in half a second. I
suggest the lane adopts it: `git apply
docs/reviews/SW-7469-probes/review-tests.patch` (it needs formatting, and a
skip when there's no clang).

### Smaller

**4. An empty stack report is accepted.** `Frames::add` checks each line it is
given, not that every function has one (`c_backend.rs`, from line 910). Run: with a
clang whose `.su` files are empty, the build succeeds, says "frames of at most
0 bytes" and reserves 16 MiB. The program would then crash in a deep
recursion instead of stopping with an error. A missing file is an error
already (`clang.rs:457`, read). Fix: refuse unless every function in
`part.lines` was reported.

**5. Ctrl-C while clang runs leaves its temporary folder.** Run: 880 KB left
for a small program. Nothing handles the signal. `build`'s own `TempDir`
(`build.rs:840`) has the same gap, so this is a ticket for both.

**6. `tls_value` would be translated as `symbol_value`.** The
`UnaryGlobalValue` arm (`c_backend.rs:791`) doesn't look at the opcode. It is
the only instruction I found accepted with the wrong meaning. n1 doesn't use
it. Fix: match `Opcode::SymbolValue`.

**7. Failures lose finished work.** Parts are kept only after all of them
compile, so one failure or a Ctrl-C throws away the others (read). It costs
time only.

## The questions, one by one

1. **The emitter.** Right for everything tested. Run: 121 small functions,
   each on 3,721 pairs of words, by Cranelift's JIT and by clang, all equal.
   They cover arithmetic, division, shifts by the width and more, overflow
   flags, all ten comparisons, extension, `select`, branches, jump tables,
   swapped block parameters, and loads and stores at 8, 16, 32 and 64 bits,
   unaligned too. By reading: calls, `func_addr`, `symbol_value`, the stack
   pointer and traps. Unknown instructions and types are errors, except
   finding 6. Memory flags are ignored; a big-endian load would be read as
   little-endian, and n1 makes none.
2. **Undefined behaviour.** Aliasing, alignment, overflow, shifts and division
   are handled. Finding 1 is the one hole in `slots.rs`: joins, loops, slots
   written in parts, and escapes through stores, jumps and calls are sound
   (read). Data is declared `const`, and is: every `declare_data` in the
   crate's own code is read-only. Run: six programs built with
   `-fsanitize=undefined` did as Cranelift's did. That tool doesn't find
   uninitialised reads.
3. **Calling convention.** Widths are computed over the whole program before
   it is split, so parts agree. Words past the eighth go through `sw_args`,
   which is safe because one thread runs program code. x22 is never touched, so
   Rust's value survives. The probe compile rejects a clang that uses either
   register. Finding 2 is the exception for the counter.
4. **Stack.** Copies are counted by source line, inlined frames are in their
   caller's, and Apple's cold-code splitting is switched off and probed for.
   Only finding 4 is open.
5. **Caches.** The key holds the C, clang's `-v` output with its path, size and
   time, and this crate's source. Options are in the `-v` output. Run: a
   damaged file is compiled again; three builds at once on one cache all work;
   a clang script replaced at one path with the same size and the time set back
   is noticed, because its options differ. Not noticed: a compiler behind a
   wrapper, rebuilt with the same version text and options. The SW-7471 fix is
   complete: `Cargo.toml`, `build.rs` and all of `src`, hashed once when the
   crate is compiled.
6. **Running clang.** Spaces in paths work (run). `CPATH`, `C_INCLUDE_PATH` and
   `CCC_OVERRIDE_OPTIONS` cause a new compile, never a stale one;
   `NIX_CFLAGS_COMPILE` is removed (run). `STITCHWORT_JOBS` limits the clangs
   (read). gcc, a missing clang and a failing clang give clear errors (run).
   Folders are removed after success and failure; Ctrl-C is finding 5.
7. **Without the flag** clang isn't looked for (run, with a logging `clang`
   first on the `PATH` and another linker). The ordinary route's code is the
   same apart from the cache key (read; I didn't compare objects).
8. **Guide, help, errors.** True as far as I checked, and clear. Apple's own
   clang works: run on two programs with Apple clang 21.0.0.
9. **Tests**: below.

## Mutations

Each was planted alone and undone. "Lane's tests" are the nine `optimize::`
tests and the `slots::`, `clang::` and `c_backend::` unit tests.

| Mutation | Lane's tests | The comparison test |
|---|---|---|
| signed comparison made unsigned | **missed** | caught |
| block parameters assigned one after another | **missed** | caught |
| every store 8 bytes wide | **missed** | caught |
| unsigned right shift made signed | **missed** | caught |
| overflow flag always 0 | the step-limit test | caught |
| words past the registers stored in the wrong order | six `optimize::` tests | not covered |
| `musttail` dropped | **missed** | not covered |
| slot analysis: union at joins | its unit test only | not covered |
| slot analysis: marks nothing | its two unit tests only | not covered |
| x22 not reserved | seven `optimize::` tests, by the probe compile | caught, the same way |

- Without `musttail`, clang 21 at `-O1` still seems to make these tail calls,
  as the constant-stack test passes. So that mutation may change nothing today.
- No end-to-end test depends on the slot analysis: with it off, every program
  still gave the right answer.

**Never reached by the `optimize::` programs** (I logged every instruction the
emitter wrote): signed comparisons, `sshr`, `urem`, `umax`, `bxor`, `bnot`,
`ineg`, `uextend`, `sextend`, `usub_overflow`, `trapz` and `trapnz`,
`func_addr`, `symbol_value`, every 16-bit operation, and the narrow loads and
stores (`uload8`, `istore8` and so on). The comparison test covers these except
`func_addr`, `symbol_value`, and a `trapz` or `trapnz` that fires.

## Tests run

Release build, nixpkgs clang 21.1.8: the 17 tests asked for, all passed, none
skipped (44 s). The mutations reran the same 17.

## Not checked

- Linux and x86-64, where the counter and widths differ.
- Speed: none of the performance log's figures were measured again.
- `--count-bodies` with `--optimize`, the only user of `symbol_value`.
- Exit codes when a trap fires: clang's trap instruction differs from
  Cranelift's, so the signal may differ. Traps mark internal errors.
- Uninitialised reads by a tool.
- Whether the fix for finding 2 costs any speed.

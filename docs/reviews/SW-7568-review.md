# Review: `Float`, small `Int`, `Array.size` and a missed `getOr` in line (SW-7568)

23 December 2026, Opus. Commits 9a46043638, bbc48bfcaa and 77190bbe47, against
Brief 1 of [SW-7559-floats-and-arrays.md](SW-7559-floats-and-arrays.md).

**Verdict: merge.** I found no wrong result, by reading or by running. There
are two small gaps in the tests, neither a reason to wait.

## Findings

1. **Minor, tests: on arm64 no test fails if a NaN result is left as the
   processor made it.** The builder says so in the performance log, and its
   mutation `nan-unmarked` passes both tests. arm64's own NaN is the one NaN;
   x86-64's has the sign set. I compiled the emitted statements for x86-64 and
   ran them under Rosetta: without the test for a NaN, 80 results on pairs of
   15 edge values are `0xfff8000000000000`; with it, none, and every result is
   arm64's. `inline_numbers_agree_to_the_bit` would show such a NaN on x86-64,
   where it sorts below everything and so prints without its `=NaN`. The quick
   tier has that test, so Overmind (x86-64) runs it after the push. Read that
   run's result: it is the first real run of this code on x86-64.
2. **Minor, tests: clang's code for these operations isn't checked on x86-64
   by the rolling run.** The quick tier has none of `optimize::`, and
   `the_c_means_what_cranelift_means` counts every NaN as 0 (rightly, as the
   IR doesn't say which NaN). Running
   `optimize::optimized_inline_numbers_agree_to_the_bit` once on Overmind would
   close it.

## What I checked and found sound

**Each operation against the runtime.**

- `+ - * /` and `sqrt` are the same IEEE operations as `prims::float`, and any
  NaN becomes the one NaN. `neg` flips the sign except of the one NaN; `abs`
  clears it. Both match `FloatNative::on_bits`.
- `less` and `leq`: the key (the bits, all but the sign's turned over when it
  is set) orders as `total_order` does: -infinity lowest, `-0.0` (-1) just
  below `0.0` (0), the NaN greatest. The IEEE three are false for a NaN.
- `ofNat` takes any `Nat` of 64 bits and rounds to nearest, ties to even, as
  `nat_to_f64` does; a bigger one takes the call.
- `Int`: overflow of `+ - *`, the negation of the least `Int`, and a `Nat` of
  2^63 or more take the call. `Value::int` gives the one form there.
- `getOr`: a small index is compared unsigned with the length, and a big one
  takes the call. An empty array and an index of 2^64 are right too.

**A stored NaN is the one NaN.** `Value::Float` is built in one place in the
crates' code, `Value::float`. Literals, the constant pool, a built program's
tables (`linked.rs`) and `ofBits` go through it. The codec carries a literal's
bits, which reach a value only through it. The only other writer is the new
inline code.

**The trap can't be reached by a call that returns.** For each operation in
`call_only_panics`, `prims::eval` panics on any operand of another kind, erased
ones included. `ofNat` is rightly left out. A program that would get there
stopped at the same call before this change.

**Steps and allocations.** `number_cost` is 0 unless an operand is big, and
those take the call, which still charges. One random program needs exactly the
same least step limit natively and on the machine (2,974,640: both stop at one
less).

**Ownership.** Operands are borrowed on every path. The default is counted
before the old value of the result's register is dropped, so it is safe where
they are the same register. Three million reads with a fresh default that owns
a cell, and a million with big `Nat`s, peak at 3 MB. `same_trace` compares the
counts with the machine's.

**clang.** Nothing turns fast-math on: the flags are fixed at `-O1` with
`-ffp-contract=off`, and `NIX_CFLAGS_COMPILE` is removed. Bits move by
`__builtin_memcpy`; the signed overflow builtins write through the signed type
of the same width, with strict aliasing off and `-fwrapv`. A float never
crosses a call, a return or memory in the C. In the x86-64 assembly of a real
program there is no fused instruction and no call of `sqrt`, and the NaN tests
are kept.

**Cranelift 0.136.2, x86-64, by its source.** `addsd`, `subsd`, `mulsd`,
`divsd` and `sqrtsd`; `ucomisd` with the parity flag for unordered and for
equal, and the operands swapped for `<` and `<=`, which makes a NaN false. A
`u64` of 2^63 or more is halved keeping its lowest bit, converted and doubled,
which rounds correctly. The overflow operations read the overflow flag. It
never folds a constant operation whose result is a NaN.

**Random programs.** 200, each on 5 lines of input read at run time: `run
--machine`, `build --native` and `build --native --optimize` printed the same
every time, and so did the 40 also built with `STITCHWORT_NATIVE_PARTS=3`.
Each has four `Float` functions and three `Int` ones over random expressions,
with comparisons as values and as branches, and loops, records and arrays. The
values include both zeros, subnormals, the infinities, the NaN, 2^53, 2^63 and
2^64 and their neighbours. Results show the bits and the place in the total
order.

## Not checked

- The compiler itself on x86-64: this machine has no Rust library for it. Only
  the C statements ran there (under Rosetta).
- The performance figures, and Linux's `sqrt` without `errno`.
- The step limit on more than one random program; two others ran out of time.

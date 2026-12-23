# Big numbers: why bigfact is slow, and `log2` (SW-7589, SW-7588)

23 December 2026. A diagnosis and a design; nothing in the compiler or std has changed. "Measured"
means instructions or cycles counted on Speedwell that day; "modelled" means the same sequence of
big-number operations run in a small Rust program; "estimated" means worked out from those. The
machine was busy, so trust instructions first: cycles for the same run moved by up to about 15%.
The programs are in [SW-7589-probes](SW-7589-probes).

## In short

**bigfact is slow because our library's multiplication is.** `num-bigint` 0.5.1 stops at Toom-3:
ten times the digits cost 29 times the work, where GMP's costs 13 times. Its division is already
the recursive one the ticket suggested writing (Burnikel and Ziegler, since 0.4.7), but it is built
on that multiplication, so it is slow for the same reason. Dividing the factorial up is 80% of
bigfact, and four fifths of that is divisions by numbers of 74,000 digits or more.

**bigfact also does every division twice**, once for `n / p` and once inside `n % p`, which is
defined as `n - (n / p) * p`. Lean does both too, but its `%` needs no extra multiplication.
Nothing else around the calls costs anything: ours and bare `num-bigint` agree within 5% from 10^6 bits up.

**A prototype closes most of the gap**: multiplication by number-theoretic transforms and division by
Newton's method, about 170 dense lines on top of `num-bigint`, with no new dependency.

| Operation | Bits | Ours, Mcycles | Lean's (GMP) | Ours / Lean's | Prototype, Mcycles | Why ours is slower |
|---|---|---|---|---|---|---|
| multiply | 10^4 | 0.054 | 0.023 | 2.3 | same as ours | inner loop: Rust against GMP's assembly |
| multiply | 10^5 | 1.60 | 0.53 | 3.0 | 1.1 | the same, and Toom-3 against Toom-4 and up |
| multiply | 10^6 | 48.7 | 7.0 | 7.0 | 9.1 | no FFT |
| multiply | 10^7 | 1,440 | 102 | 14 | 131 | no FFT |
| divide, 2n bits by n | 10^4 | 0.116 | 0.031 | 3.7 | same as ours | inner loop |
| divide | 10^5 | 3.84 | 0.86 | 4.5 | same as ours | slower multiplication |
| divide | 10^6 | 119 | 15.1 | 7.9 | 28.7 | slower multiplication |
| divide | 10^7 | 4,330 | 192 | 23 | 353 | slower multiplication |
| remainder | 10^6 | 167 | 19.6 | 8.6 | not timed | a division, a multiplication and a subtraction |
| remainder | 10^7 | 5,420 | 266 | 20 | not timed | the same |
| print | 10^6 | 141 | 33 (GMP called directly) | 4.3 | not timed | slower division |
| `log2` | 10^6 | about 200,000, and about 74 GB (estimated) | 0.17 | | about 6 | a step per bit, each a whole division |

Lean and ours are measured through compiled programs, the prototype in Rust. Lean's own `toString`
is quadratic, so its print row is GMP's.

**bigfact as a whole:** 28.4 G instructions and 6.7 G cycles now, against Lean's 5.2 G and 1.13 G
(measured: 5.4 and 6.0 times). With the prototype, about 12.0 G and 2.5 G (modelled: 2.3
and 2.2 times Lean's). Sharing the two divisions as well should give about 7.8 G instructions (estimated: 1.5 times).

**`log2` needs no native.** Splitting at 2^64, 2^128, 2^256 and so on, in plain Stitchwort, measured
10^6 bits in 20 M instructions and no noticeable memory. std's `Float` already has such a function,
with its proof.

**Recommended:** put the prototype's arithmetic in the runtime only, leaving the kernel alone; share
`n / p` with `n % p` in the compiler; rewrite `Nat.bitLength`'s body in std with its theorems kept.

## Where bigfact's time goes

Modelled in Rust with `num-bigint`: 28.8 G instructions in all, against 28.4 G for the real program,
so the model is a fair one.

| Part | Now | Prototype | dashu-int 0.6.4 | malachite-nz 0.14.0 |
|---|---|---|---|---|
| the product tree | 4.33 G | 1.81 G | 1.57 G | 0.77 G |
| the powers of ten, by squaring | 1.45 G | 0.31 G | 0.33 G | 0.13 G |
| the digits: `/` and `%` | 22.99 G | 9.83 G | 11.44 G | 5.88 G |
| **all, instructions** | **28.8 G** | **12.0 G** | **13.3 G** | **6.8 G** |
| **all, cycles** | **7.2 G** | **2.5 G** | **3.4 G** | **1.6 G** |
| the digits, if each pair shared one division | 9.6 G | 4.2 G | 5.0 G | 2.6 G |

The digits by size, now (M instructions, `/` + `%`):

| Divisor, digits | 1,179,648 | 589,824 | 294,912 | 147,456 | 73,728 | 36,864 | 18,432 | all smaller |
|---|---|---|---|---|---|---|---|---|
| now | 2,734 + 3,746 | 1,912 + 2,677 | 1,389 + 1,935 | 1,116 + 1,548 | 744 + 1,059 | 508 + 727 | 349 + 495 | about 2,050 |
| prototype | 487 + 714 | 496 + 690 | 436 + 610 | 489 + 668 | 504 + 678 | 525 + 693 | 349 + 495 | about 2,050 |

Printing the last pieces, 18 digits at most, is inside "all smaller". A profile of the real program
agrees: about 65% of the samples of its main thread are in `num-bigint`'s `mac3`, its multiplication,
and 6% in the base case of division.

What the prototype leaves is mostly the middle sizes, 100 to 2,000 words, where GMP's assembly is
2.5 to 3 times better per operation than `num-bigint`. No large-number algorithm helps there.

### Around the calls

- **Two divisions.** `Nat.div n d` is `Nat.divFuel n n d` (`std/core/Division.sw:38`), which is native.
  `Nat.mod n d` is `n - (n / d) * d` (line 45), with no native of its own, and the compiler has no
  common-subexpression pass (`docs/proposals/constant-hoisting.md:103`). So `n / p` and `n % p` make
  two divisions, a multiplication and a subtraction. `num-bigint` finds the remainder each time and
  it is dropped. `Nat.divMod` doesn't help: it is defined as the pair of the two.
- **Clones and conversions.** None that matter. `div_fuel`, `nat_mul` and `nat_sub`
  (`crates/rt/src/prims.rs`) borrow their operands, and the result moves into its cell. `nat_to_text`
  clones the number once, and `nat_to_int` copies it: linear, and small beside the printing.
- **A missed shortcut.** `div_rem_magnitude` handles quotients under 62 bits in linear time, but only
  `Int` uses it; `Nat`'s `div_fuel` calls the general division. The build lane can fix that in passing.

## The algorithms

From the source of the version in `Cargo.lock` (0.5.1), in 64-bit words:

| Operation | `num-bigint` 0.5.1 | GMP 6.3.0 |
|---|---|---|
| multiply | long to 32 words; Karatsuba to 256; Toom-3 beyond, without limit; the longer operand halved when it is twice the other (`biguint/multiplication.rs`) | long, Karatsuba, Toom-3, 4, 6.5, 8.5, then FFT ([manual](https://gmplib.org/manual/Multiplication-Algorithms.html)) |
| square | no special case: costs a multiplication | cheaper than a multiplication: 0.69 of one at 10^6 bits (measured) |
| divide | Knuth's D; Burnikel-Ziegler when the divisor is over 64 words and the dividend over 128 (`biguint/division.rs`) | not looked up; it grows as its multiplication does (measured) |
| to decimal | repeated division by a word; divide and conquer from 32 words (`biguint/convert.rs`) | not looked up |
| from decimal | quadratic at every size | subquadratic (measured) |

Growth from 10^6 to 10^7 bits, measured in instructions:

| | `num-bigint` | prototype | dashu | malachite | GMP |
|---|---|---|---|---|---|
| multiply | 29 times | 13.9 | 20 | 11.6 | 13.1 |
| divide | 34 times | 12.2 | 19 | 11.7 | 13.1 |

Reading a number is the worst of the text operations: 10^6 bits cost `num-bigint` 1,121 M
instructions and GMP 69 M. bigfact doesn't do it, but `Text.toNat` does. It isn't in the prototype;
dividing and conquering over the fast multiplication would fix it.

## The options

M cycles, measured in one Rust program that calls each library directly:

| | `num-bigint` | prototype | dashu | malachite | GMP |
|---|---|---|---|---|---|
| multiply, 10^5 bits | 1.65 | 1.13 | 1.12 | 0.36 | 0.49 |
| multiply, 10^6 | 50.0 | 9.0 | 11.8 | 4.5 | 6.4 |
| multiply, 10^7 | 1,544 | 131 | 250 | 52 | 93 |
| divide, 10^5 | 4.2 | same | 2.3 | 1.8 | 1.1 |
| divide, 10^6 | 124 | 28.7 | 64 | 21.6 | 17.9 |
| divide, 10^7 | 4,360 | 353 | 1,153 | 227 | 249 |

A published benchmark on an Intel machine has the same order: for ten million digits of *e*, malachite
1.67 s, GMP through `rug` 2.44, dashu 5.75, `num-bigint` 18.3
([bigint-benchmark-rs](https://github.com/tczajka/bigint-benchmark-rs)).

| Option | Gain on bigfact, cycles | Effort | Risk |
|---|---|---|---|
| **1. Our own large multiplication and division, over `num-bigint`** | 2.9 times (modelled) | small: the prototype exists | wrong answers in rare carries; about 170 dense lines of ours to look after |
| 2. Recursive division with the new multiplication | less: 3,300 M cycles for a 10^7-bit division, against Newton's 353 | | Newton is better at every size measured from 10^6 bits up |
| 3. dashu-int | 2.1 times (modelled) | medium: the runtime's number type changes | its FFT is six days old |
| 4. malachite-nz | 4.6 times (modelled) | medium, as 3 | the licence |
| 5. GMP | about malachite's (estimated) | large | the licence, and a C build |
| **6. One division for `n / p` and `n % p`** | with 1, instructions from 12.0 G to about 7.8 G (estimated) | medium: a compiler pass | the quotient is kept alive for longer |

The crates:

- **dashu-int 0.6.4**: MIT or Apache-2.0, pure Rust, `no_std`
  ([README](https://github.com/cmpute/dashu)). Released 17 December 2026, five releases since August
  ([crates.io](https://crates.io/crates/dashu-int)). Up to Toom-4, then a Schönhage-Strassen FFT new
  in 0.6.4; 0.6.3 fixed lost carries in the transform before it
  ([changelog](https://docs.rs/crate/dashu-int/latest/source/CHANGELOG.md)).
- **malachite-nz**: LGPL-3.0-only, pure Rust, derived from GMP and FLINT, frequent releases (0.15.0 on
  23 November 2026, [crates.io](https://crates.io/crates/malachite-nz)). Thirteen Toom variants, then
  an FFT over small primes ([README](https://github.com/mhogrefe/malachite/blob/master/malachite-nz/README.md)).
  0.15.0 wants rustc 1.100 and we have 1.99, so I measured 0.14.0. Our runtime is linked statically
  into every program `build --native` makes, so the LGPL's terms would reach our users' programs.
- **GMP 6.3.0** (30 July 2023): LGPL v3 or GPL v2, C with assembly ([gmplib.org](https://gmplib.org/)).
  The Rust binding builds it from source with a C compiler, `make` and `m4`, and its page doesn't say
  whether wasm32 works ([gmp-mpfr-sys](https://docs.rs/crate/gmp-mpfr-sys/latest)). The browser build
  would need a second library beside it.

All of `num-bigint`, the prototype, dashu and malachite compiled for `wasm32-unknown-unknown`. Run as
wasm in Node, the prototype gave `num-bigint`'s answers at the five sizes tried, and at 10^6 bits took
8.3 ms against 44.9 to multiply and 26 against 113 to divide.

### Trust

The kernel uses `num-bigint` for the numbers in proofs (`crates/core`: `value.rs`, `native.rs`). Option
1 leaves that alone: numbers stay `BigUint`s, and only `crates/rt`'s calls change. `crates/rt` depends on
`crates/core`, not the other way round, so no proof would rest on the new code. What a compiled
program prints, and what `test` reports for a big number, would.

Options 3 to 5 would either change the kernel's numbers too, or convert at the border between the two.

### The prototype

- **Multiply**: three transforms modulo primes just under 2^62, of length 2^k or 3 × 2^k, joined by
  the Chinese remainder theorem. Used when the smaller operand has at least 1,000 words (64,000 bits,
  19,000 digits); below that it is `num-bigint`'s, unchanged.
- **Divide**: a reciprocal by Newton's method to half the quotient's length, then two steps of
  quotient, each corrected against the true remainder. The products whose top half is known in advance
  use a transform of half the length. Used from 1,200 words.
- **Checked** against `num-bigint` on about 2,200 random pairs, lengths unequal, a fifth of them
  mostly words of all ones and zeros, and products plus or minus a little, with the thresholds lowered
  to 20 to 30 words, and 40 pairs of up to 8,000 words at the real ones. An early version failed at
  once on a word above four times the prime, so the all-ones cases earn their place.
- **Memory**: a multiplication at 10^7 bits needs about 25 MB for a moment (estimated); its operands
  are 1.25 MB each.

## SW-7588: functions that go bit by bit

"10^5 bits" is measured, less the cost of making the operands. All but `toText` are quadratic, so
10^6 bits would be about 100 times more (estimated).

| Function | How it is defined | 10^5 bits, M instructions | Peak memory | Lean, 10^6 bits | What to do |
|---|---|---|---|---|---|
| `bitLength`; so `log2`, `ceilLog2`, `nextPowerOfTwo` | halving, not a tail call: every half is kept | 1,490 | **739 MB** | 0.28 | **rewrite in std** |
| `pow` | one multiplication for each unit of the exponent | 570 (3^63,093) | small | 32 | **a runtime native** |
| `shiftRight`; so `testBit` | a halving per place shifted | 127 (by 5,000 places) | small | 0.9 | a native if wanted |
| `shiftLeft` | a doubling per place | 38 (by 5,000 places) | small | not timed | a native if wanted |
| `xor`, `or` | halving both | 9,800; 18,300 | **2.9 GB**; 2.8 GB | 0.8 | a native if wanted |
| `and` | halving both, and multiplying them whole for one bit | **277,000** | 4.2 GB | 0.8 | first use `(m % 2) * (n % 2)` |
| `gcd` | Euclid, a division per step | 9,750 | small | 721 | leave |
| `sqrt` | binary search from the whole range | unfinished after 25 s (1,020 at 10^4) | | not timed | start the search from `bitLength` |
| `digits` | a digit at a time | 1,440 | small | not timed | leave; `toText` has a native |
| `toText`, `toNat` | natives in the runtime | 13 for `toText` | small | | gain from SW-7589 |

There is no `popCount` or `isPowerOfTwo` for `Nat`. `Mod.pow` already squares repeatedly.

**How natives work here.** There are two kinds:

- *Kernel natives*: six, in `crates/core/src/native.rs` (`add`, `sub`, `mul`, `leq`, `eqNat`,
  `divFuel`). Proofs rely on these. A seventh would add its code to the trusted kernel.
- *Runtime natives*: tables in `crates/rt/src/natives.rs`, such as `Nat.toText`'s. Each is bound to
  its definition by content hash and tested against it. Only a program's answers rely on these;
  proofs still compute with the definition.

**`bitLength`.** One step in both proofs and programs would take a kernel native. It isn't worth it,
because std can get nearly there with nothing new to trust:

- *At run time*: splitting at 2^64, 2^128, 2^256 and so on, then halving the last piece, took 20 M
  instructions at 10^6 bits, once the number is made, and about 2 MB (measured, `SW-7589-probes/fast.sw`).
  The answer was right.
- *In proofs*: checking `Nat.bitLength (Nat.pow 2 4000) = 4001` costs about 0.14 M instructions a bit
  now (measured). The split needs a division for each doubling and at most 64 halvings, fewer if the
  powers go down to 2^1.
- *The theorems stay.* Only `Nat.bitLengthZero` and `Nat.bitLengthSome` open the definition
  (`Nat/Bits.sw:52` and `55`); the others follow from them. `Float.Model.bitLengthBy` is this algorithm
  up to 8,192 bits, and `Float.Theory.bitLengthBySpec` proves it.

So the definition's body changes, though what it means, and each theorem about it, doesn't. If the
halving definition must stay as written, a runtime native bound to it is the alternative: it fixes
programs, not proofs.

**`pow`** can't go the same way: proofs use `pow b (Succ e) = pow b e * b` by computing all over std. A
runtime native keeps the definition and squares repeatedly: 3^630,930 took under 400 M instructions
that way in Stitchwort, while `ops.sw` needed 86,700 M to make that and 5^420,620 with `Nat.pow`.

## Decisions

| | Question | Recommendation |
|---|---|---|
| 1 | Our own large multiplication and division in the runtime? Programs' answers would rely on it, proofs not | **yes** |
| 2 | A new dependency instead: dashu, malachite or GMP? | **no**: dashu gains less and its FFT is new; the other two bring the LGPL into users' programs |
| 3 | Should the kernel use the new arithmetic too? | **no** |
| 4 | Change the body of `Nat.bitLength`, keeping every theorem, instead of adding a native? | **yes** |
| 5 | A runtime native for `Nat.pow`? | **yes**: the first operation to go wrong in any program with big powers |
| 6 | Runtime natives for `xor`, `and`, `or`, the shifts and `gcd`? | **not until a program needs them**; fix `and`'s multiplication now |

Sharing the division (option 6) changes no answer, so I read it as the orchestrator's call. It does
change step counts, and a big quotient can live longer.

## Briefs

### SW-7589, stage 1: the runtime's multiplication and division (Opus, 40 min)

- **Goal**: bigfact at 13 G instructions or fewer (from 28.4 G), with nothing slower below 64,000 bits.
- **Files**: new `crates/rt/src/bignum.rs` (and `bignum/ntt.rs`), from
  `SW-7589-probes/fast.rs` and `ntt.rs`; `crates/rt/src/prims.rs` (`nat_mul`, `div_fuel`, `IntMul`,
  `div_rem_magnitude`).
- **Change**: write the prototype out readably, with the bounds that keep each word below 2^64 stated
  where they are used. Leave out `bz`. Use it at or above the two thresholds, and send `div_fuel`
  through `div_rem_magnitude`. The prototype casts `u64` words to `u32` pairs, which assumes a
  little-endian machine: use `to_le_bytes` or say so. No change in `crates/core`; `num-bigint` stays.
- **Tests**: random operands against `num-bigint` with the thresholds lowered; words of all ones and
  zeros; lengths of 2^k and 3 × 2^k words, and one either side; `q * d + r = n` with `r < d`; dividends
  just below and at multiples of the divisor; a few at the real thresholds. Bigfact's answer is
  8850114. Run `cargo check` for wasm32.
- **Stop lines**: any mismatch not explained in 15 minutes; any slowdown below 64,000 bits over 1%; a
  need to touch `crates/core`.
- **Next, if wanted**: printing and reading by divide and conquer over it (Sonnet, 25 min).

### SW-7589, stage 2: one division for `n / d` and `n % d` (Opus, 40 min)

- **Goal**: bigfact at about 8 G instructions after stage 1.
- **Files**: `crates/rt/src/opt.rs`, and its tests.
- **Change**: where one body computes `divFuel n n d` twice on the same variables, and the first is
  always reached before the second, name the first and use it again. Only `divFuel`, not a general pass.
- **Tests**: a snapshot of the lowered code for `f (n / d) + g (n % d)`; the two in different branches,
  which must not be shared; a zero divisor.
- **Stop lines**: a small-number benchmark slower by over 1%, since a machine division is cheap and
  keeping its result may not be; peak memory of bigfact up by over a quarter. If small numbers suffer,
  report before going further.

### SW-7588: `Nat.bitLength` by splitting (Sonnet, 30 min)

- **Goal**: `Nat.log2` of a 10^6-bit number in under 50 M instructions and 20 MB; every existing
  theorem about `bitLength` and `log2` with its statement unchanged.
- **Files**: `crates/elab/src/std/Nat/Bits.sw`; perhaps lemmas moved from `Float/Theory.sw`.
- **Change**: as in `SW-7589-probes/fast.sw`, with a branch on size first, so that a call on an unknown
  number stays a call. Keep the halving version as `Nat.bitLengthSlow`, prove the two equal, and prove
  `bitLengthZero` and `bitLengthSome` through it. Correct the doc comment ("one step per bit"). In
  `Nat.and`, take the low bit as `(m % 2) * (n % 2)` and re-prove `andSome` and `andMod`: their
  statements mention `m * n % 2`, so check first that they can stay.
- **Tests**: the existing `Nat.bitLength` and `Nat.log2` tests; one at `Nat.pow 2 100000`; check `Nat/Bits.sw`,
  `Float/Model.sw`, `Float/Theory.sw` and `Aoc.Year2026.Day04.Periodicity`; the hash snapshots.
- **Stop lines**: a theorem's statement has to change; a small number costs more steps than now.

### SW-7588: a runtime native for `Nat.pow` (Sonnet, 25 min), if decision 5 is yes

- **Goal**: 3^630,930 in under 500 M instructions.
- **Files**: `crates/rt/src/natives.rs` (a table for `Nat`, beside the text one), `ir.rs`, `wire.rs`,
  `prims.rs`, `profile.rs`; `crates/core/src/registry.rs` for the name; `crates/js/src/expr.rs`.
- **Change**: bind it by content hash as `Nat.toText` is; square repeatedly with stage 1's multiplication.
- **Tests**: against the definition for bases and exponents from 0 to 12, and one large power; the pinned
  hash test; the JS one.
- **Stop lines**: it needs a change to what the kernel computes; the limits on steps or memory stop
  catching a huge power (`2 ^ 10^12` must still be refused, not attempted).

## Not found out

- How the prototype's thresholds should differ on Intel or in the browser. In wasm, multiplication broke
  even below 1,000 words and division between 1,000 and 2,000, with the thresholds set low.
- Where GMP switches algorithm on this machine, and which division it uses at these sizes.
- Whether dashu's optional `fma-ntt` feature would close its gap; I used the default build.
- `sqrt` at 10^5 bits, and everything in the second table at 10^6 bits: too slow to run.

## Found on the way

**The checker hangs on a power by squaring with a literal amount of fuel.** `SW-7589-probes/hang.sw`
calls `fastPow 40 3 e` for an unknown `e`; `check` hadn't finished after 25 seconds, nor `build` after
two minutes, with the time in `mac3` under the elaborator. It looks as if the 40 is unfolded with the
base squared each time, towards 3^(2^40). Written `fastPow e 3 e`, it builds at once. Worth a ticket.

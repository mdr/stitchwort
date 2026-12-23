# Why n-body, fannkuch and collatz run 4 to 15 times slower than Lean (SW-7559)

23 December 2026, Opus. A diagnosis; no compiler code is changed. Everything is
compiled with `build --native --optimize`. Numbers are **[measured]** unless
marked **[estimated]** or **[read]** (from the code). Probes:
[SW-7559-probes](SW-7559-probes/README.md).

## The answer in half a page

**Only a few operations are compiled to machine code where they are used:
`Nat` arithmetic, comparisons of `Nat` and `Int`, `Array.getOr` and
`Array.set`. Every other primitive is a call into the runtime, at 25 to 40
cycles where the processor needs one to four.** That includes every `Float`
operation, `Int`'s `+`, `-` and `*`, and `Array.size`. The usual ten programs
hardly use these, so they never showed it. The rest of the gap comes from arrays that go
through lists or `Option`s, a fold in `Partial` code that is never compiled to
a loop, and loops that ask again and again whether a number is small.

| Program (times Lean) | Cause | Share of the gap | Fix |
|---|---|---:|---|
| **n-body** (15.2) | each `Float` operation is a call into the runtime | 70% | 1: put them in line |
| | the loop is split over three functions, so what is known about a value is lost between them | 13% | 5: one function a loop |
| | `Array.map` makes a list, maps it and makes an array | 7% | 3: arrays without lists |
| | asking whether each of a record's `Float`s needs counting | 3% | none now |
| | the rest: wide records, freeing them through the runtime | 7% | none now |
| **fannkuch** (7.1) | `Array.swap` makes two `Option`s and takes them apart | 54% | 2: read without the `Option` |
| | `Array.copy` goes through a list | 25% | 2: a real copy |
| | `reverse`'s repeated questions about numbers and the array | 13% | 5, 6 |
| | the rest | 8% | |
| **collatz** (4.1) | asking whether numbers are small, and whether to free them | 54% | 6: a loop for small numbers |
| | a fold with a `Partial` step: 7,800 instructions an element (its list, SW-7560, is about 2 of the 49 [estimated]) | 49% | 4: compile it to a loop |
| | the rest (we are ahead of Lean here) | -3% | |

**What to do first.** Fix 1 makes n-body 2.9 times and spectral-norm 3.4 times
faster. Fix 2 makes fannkuch 3.1 times faster. These come from the real
programs with the compiled C or the source changed, answers checked. Fix 1 is
small and fix 2 not much larger. **They do almost nothing for the usual ten:** about 0.3% [estimated from
counted calls].

**spectral-norm was no evidence that our Floats are fast.** Lean's program
spends most of its time in `Float.ofNat`, which goes through a big-number text
parser (`__gmpz_set_str` tops its profile). Ours makes the same slow calls as
n-body: 4 primitive calls an element, about 590 of its 911 instructions.

## 1. The steps

Least of 5 runs in a quiet window (`dev/quiet`), start-up taken off. Each row
changes one more thing than the row it names.

**n-body, 200,000 steps**

| | G instructions | G cycles | times Lean |
|---|---:|---:|---:|
| as it is | 13.06 | 2.182 | 15.2 |
| A. Float operations in line | 3.88 | 0.759 | 5.3 |
| B. A, and the drift changes the array in place, no lists | 3.36 | 0.610 | 4.2 |
| C. B, and the pairs' loop is one function | 2.94 | 0.572 | 4.0 |
| D. C, and nothing joins the fast path again | 2.07 | 0.345 | 2.4 |
| E. D, and the record's fields known to be `Float`s | 1.80 | 0.294 | 2.0 |
| Lean | 0.71 | 0.144 | 1 |

- D without C gives nothing (0.759 on A): clang can only use what it knows
  within one function. The table above counts C and D together.
- Passing body `i` as seven arguments instead of a record changes little
  (at 100,000 steps, start-up included: 0.201 G against 0.188 with the record).
  Loop records (SW-7484) already do this.

**fannkuch, 9**

| | G instructions | G cycles | times Lean |
|---|---:|---:|---:|
| as it is | 6.20 | 1.025 | 7.1 |
| `swap` written with `getOr` and `set` | 3.28 | 0.552 | 3.8 |
| the copy made by a loop into a kept array | 5.09 | 0.819 | 5.7 |
| both | 2.15 | 0.330 | 2.3 |
| both, and `reverse` as a hand-written loop on small numbers | 1.28 | 0.212 | 1.5 |
| Lean | 0.60 | 0.144 | 1 |

With both, writing `reverse` and `shiftDown` so that each is one function takes
0.343 to 0.304 (start-up included, not in the quiet window).

**collatz, 600,000**

| | G instructions | G cycles | times Lean |
|---|---:|---:|---:|
| as it is | 13.54 | 2.486 | 4.1 |
| the fold written as a loop | 8.69 | 1.568 | 2.6 |
| that, and a hand-written loop on small numbers in front | 1.90 | 0.548 | 0.9 |
| Lean | 1.77 | 0.605 | 1 |

**spectral-norm, 400:** 0.928 G cycles as it is, 0.273 with Floats in line
(Lean 1.107).

## 2. One operation at a time

A loop with one thing in it, a million turns, on a shared machine: read cycles
to about 15%.

| A turn | instructions | cycles |
|---|---:|---:|
| nothing | 23 | about 0 |
| `Nat`: `+` / `*` / `/ 2` / `% 2` / `<` | 29 / 43 / 42 / 66 / 50 | 3 to 6 |
| `Int`: `<` | 40 | 2 |
| `Int`: `+` | 219 | 30 |
| `Float`: 16 of `+ - *`, each | 162 | 27 |
| the same, the two numbers in a record / in an array | 163 / 164 | 28 / 27 |
| `Float`: `<` | 236 | 42 |
| `array.getOr`, inside / past the end | 46 / 236 | 5 / 31 |
| `array.set` | 35 | 5 |
| `array.size` | 204 | 29 |
| `match array.get i` | 436 | 87 |
| `array.swap` | 757 | 155 |
| `array.copy.set`, 10 elements | 4,366 | 769 |
| `array.map`, 10 elements | 5,301 | 902 |
| a record of 3 in an array: read a field / replace it | 90 / 238 | 9 / 30 |
| a record of 7 in an array: replace it | 301 | 40 |
| a function value from `Float` to `Float`, applied | 185 | 30 |
| a counting loop: by recursion on a `Nat` / `Partial` / `decreasing` | 43 / 64 / 93 | 4 / 5 / 10 |
| `foldLeft` over a range: a pure step / a `Partial` step | 302 / 7,838 | 67 / 1,670 |
| the `Partial` step in a hand-written loop | 151 | 17 |
| `map` over a range with a `Partial` function | 9,915 | 2,165 |

So a record, an array or an argument makes no difference to a `Float`: the call
is the whole cost.

## 3. The causes in the code

**What goes in line** is a list in `prim` and `prim_owned`
(`crates/native/src/n1.rs`) and `comparison`: `Nat` add, sub, mul and divide,
five comparisons, `getOr`, `set`, ticks and holes. Everything else spills its
operands to the stack, passes their addresses to `sw_prim`, which looks the
operation up, decides whether to charge steps, dispatches twice, and drops the
old value of the result's slot **[read]**. No document gives a reason for
leaving Floats out. `SW-2450-benchmark-breadth.md` noted that "the ten can't
see a float slowdown". A missed `getOr` takes the call too.

**Nothing is boxed.** A `Float` is the word itself beside its tag, in a
register, a record or an array. A `Body` is one cell of 7 times 24 bytes, where
Lean's is 56 bytes of plain doubles. Both languages allocate one new `Body` a
pair (the array still holds the old one) and free the old. Lean boxes a `Float`
in an `Array Float`; we don't.

**`Array.swap`** is two `%ArrayGet`s, each building a `Some`, then a `match`
that takes it apart. The optimiser removes a constructor built in the IR, but
these are built inside the runtime. Any `match array.get i` pays this.

**`Array.copy`** is `%ArrayFromList(%ArrayToList(a))`, and `map` the same around
`List.map`. The cells come from the allocator and go to our free list when
dead, so the list fills to its limit: fannkuch's peak falls from 82 MB to 19
without the `Option`s and to 3 without the copy's list too; n-body's from 19 to 3.

**The `Partial` fold.** `foldLeft` is copied for the step function, but the
copy still takes the effect row and the divergence as arguments and matches on
them every element, and hands its rest to `bindD` as a closure. `direct.rs`
translates `bindD` only where the next step is a known lambda or a known
function, so each element goes back to the runner. `State` with `Partial`
(SW-7546) is a neighbouring case, not the same one.

**`decreasing` loops** become two functions that call each other (`reverse` and
`reverse.%step[0]`), n-body's three. The first is only a call of the second,
but the second's own call isn't redirected. A likely reason, not tested: the
second is simplified before the first has become that small.

**Numbers in the chain.** `chainLength` takes about 130 instructions a turn, a hand-written
loop 25. Each result is "small, or whatever the runtime gave", so the next
operation asks again, and each temporary is tested for freeing. Making clang
work harder doesn't mend it: `-O3` changes nothing beyond noise. `-O2` with a
higher jump-threading limit gives 7% on this loop and 3 to 4% on rbmap, but
memory-game loses 5% (the last two are single runs).

## 4. What was already said or tried

| | Then | Here |
|---|---|---|
| Cheaper number tests (SW-7478, leaner-native-code.md §6 stage 3) | stopped: 1.5% on the ten | not proposed again as template edits. Fix 6 is another thing: a second loop, entered once, for clang's build. SW-7478 wasn't run through clang |
| Known kinds from types (SW-7477, SW-7492) | stopped: rests on trust nothing checks | step E: 3% of n-body's gap, though 15% of what D leaves. Not reopened here. Fix 1's "the result is a `Float`" needs no trust: a wrong operand already stops the program |
| Inliner limits (SW-7509, SW-2408) | in the backlog | fix 5 is a sharper case of it |
| `Array.copy` through a list (SW-5951) | in the backlog, low | a quarter of fannkuch's gap: raise it |
| Floats in line | nowhere in native-gap.md, leaner-native-code.md or the performance log | fix 1 |

## 5. The fixes, best first

"The ten" is the core ten's cycles. I counted every call of the runtime's
primitives from compiled code in them: eight make fewer than 2,000 calls of any
kind that fixes 1 and 2 touch. pidigits makes 0.45 M `Int` calls in 13.3 G
instructions, and octopus misses `getOr` 0.75 M times in 5.5 G.

| | Where | n-body | fannkuch | collatz | the ten | Size, risk |
|---|---|---:|---:|---:|---:|---|
| **1. `Float`, `Int` and `Array.size` in line** | `prim` in `n1.rs` | -65% | -3% [estimated] | 0 | -0.3% [estimated]: octopus -2.6%, pidigits -0.6% | small, low |
| **2. `match array.get i` without the `Option`; a native copy** | `opt.rs`, `natives.rs`, `prims.rs` | 0 | -68% | 0 | 0 [estimated] | small to medium, low |
| **3. `Array.map`, `foldLeft`, `tabulate` without a list** | std or `fusion.rs` | -7% (-20% after 1) | 0 | 0 | unknown | medium |
| **4. A `Partial` step in std's folds compiled to a loop** | `specialise`, `direct.rs` | 0 | 0 | -37% | 0 [estimated] | medium; ticks must agree |
| **5. One function a loop** | `opt.rs` | up to -12% (-43% after 1 and 3) | -4% (-11% after 2) [estimated from 0.343 to 0.304] | 0 | unknown | medium |
| **6. A second loop for small numbers** | `n1.rs` | 0 | -11% (-36% after 2) | -41% (-65% after 4) | unknown | large; trial first |

Fixes 1 to 3 leave n-body at 4.2 times Lean and fannkuch at 2.3. With 4 and 5,
n-body is at 2.4, collatz at 2.6 and fannkuch at about 2.0 [estimated].

- **Fix 6** is a ceiling: the loops are hand-written C. It is safe where a
  turn changes nothing before its tick, so a turn that meets a big number or a
  limit can start again in the ordinary loop. Count the ten's loops of that
  shape before building anything.
- **Bit for bit.** The same IEEE operation in line gives the same bits, with
  three things to keep. A NaN result becomes the one NaN (`Value::float`). `-0.0`
  is an ordinary value, so negation flips the sign bit rather than subtracting
  from 0. clang may join a multiplication and an addition written in one
  expression: each IR instruction is its own statement today, and
  `-ffp-contract=off` should say so.

## 6. Briefs

### Brief 1: Floats, Ints and `Array.size` in line (Opus or Sonnet, 40 min)

> **Goal.** `Float` `+ - * /`, `sqrt`, `neg`, `abs`, `ofNat` of a small `Nat`
> and the comparisons `ieeeLt`, `ieeeLe`, `ieeeEq`, `less`, `leq`; `Int` `+ - *`,
> `neg` and `toInt` of a `Nat` when small; `Array.size`; and `Array.getOr` past
> the end run in line. n-body falls by 60% of its cycles or more, spectral-norm
> by 65% or more. Stop and report if n-body falls by less than 45%.
>
> **Read.** docs/reviews/SW-7559-floats-and-arrays.md §3 and §5; `prim`,
> `compare` and `array_get_or` in `crates/native/src/n1.rs`; `float`, `int2`
> and `array` in `crates/rt/src/prims.rs`; `total_order` in
> `crates/core/src/float.rs`.
>
> **Change.** Templates in `prim`, the runtime call kept as the cold path. For a
> `Float` operand of another kind, call the runtime, which stops the program,
> and don't join the fast path again, so a `Float` result is known to be one.
> A result that isn't a number is the canonical NaN. `less` and `leq` are the
> total order (NaN has a place, -0.0 is below 0.0), not IEEE's. An `Int` that
> overflows, and a `Nat` over 63 bits becoming an `Int`, take the call. An `Int`
> operation's step charge is only for big numbers: check that a small one
> charges nothing with `number_words` on. The IR now has Float instructions:
> the C back end (`c_backend.rs`, `meaning.rs`) must write them, one a
> statement, and pass `-ffp-contract=off`.
>
> **Not in scope.** `rem`, rounding, `toInt`, `toText`; known kinds.
>
> **Tests** (named ones only): extend `FLOATS` in
> `crates/native/tests/it/s6.rs`, which compares machine and native, with every
> operation above on every pair from 0.0, -0.0, 1.0, the smallest subnormal,
> the largest double, both infinities and NaN, results shown by their bits; a
> multiplication then an addition whose fused result differs; `Int` at both
> ends of 64 bits; `getOr` past the end with a default that owns a cell. Run
> them on Cranelift and through clang. Each new one must fail with a
> deliberate mistake (no canonical NaN; a fused multiply).
> Performance log entry; the core ten within noise.

### Brief 2: `Array.get` and `Array.copy` (Sonnet or Opus, 45 min, after brief 1)

> **Goal.** A `match` on `array.get i` makes no `Option`, and `array.copy`
> makes no list. fannkuch falls by 60% of its cycles or more (measured with
> the source changed: 68%), `array.swap` from 757 instructions to 150 or less
> [estimated]. Stop and report if fannkuch falls by less than 40%.
>
> **Read.** §2 and §3 of the review; `docs/reviews/SW-7559-probes/f-swap.sw`.
>
> **Change, in `crates/rt/src/opt.rs`.** Where a local bound to
> `%ArrayGet(a, i)` is used only as one `match`'s value, bind instead, in the
> same place, `inside = i < %ArraySize(a)` and `x = if inside then
> %ArrayGetOr(a, i, erased) else erased`, and make the match an `if inside`.
> Don't move the read to the match: that would hold the array longer, and a
> later `set` would copy it. For the copy, `%ArrayFromList(%ArrayToList(a))`
> becomes a native that clones the buffer once. It must stay a copy: an array
> used again afterwards may not be changed by a `set` on the result.
>
> **Tests** (named ones only): `swap` and a `get` match at 0, the last index,
> one past it, and a big number, on arrays of numbers and of records; `copy`
> then `set` with the original read afterwards; the allocation count of `swap`
> on an array nothing else holds (0). Compare machine, native and the
> reference model (`crates/rt/tests/it/interp`), which needs the new native,
> as does `wire.rs`. The hash snapshots don't change: this is after the kernel.

## 7. Not found out

- What is left of n-body after step E (0.15 G). Freeing through the runtime is
  about a fifth of its profile; the width of the cells is a likely part.
- What fixes 3 to 6 do to the ten: I counted primitive calls, not `Partial`
  folds, loops in two functions or loops on small numbers.
- Cranelift's build (`build --native` alone): every number here is clang's.
- Fix 1 was tried on Float operations only; its `Int`, `size` and `getOr`
  parts are counted calls times §2's costs.

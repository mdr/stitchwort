# SW-9455: `k * x` stays folded for anything stuck

`2.pow 64 * n` stayed as the call while checking, for a variable `n`;
`2.pow 64 * xs.length` was unfolded 2^64 times and ended in E-RESOURCE. This
note says what each part of the checker does with a folded product, what the
rule now is, and why it is not the simplest one. It answers the four questions
of [SW-9443's note](SW-9443-closed-products.md).

## The rule

Evaluation leaves `mul k x` folded, for a number `k > 0`, if `x` is stuck **as
rule E reads it** (docs/core.md): no number and no `Succ` at its head, once
calls folded by name are unfolded and stuck sums read by R3 and R4. Otherwise,
with `x = j + x'`, it is `k·j + k * x'`, and with `x = j` it is `k·j`. `1 * x`
is kept for a variable only, and is `x` otherwise. `0 * x` is `0`.

There is no new conversion rule. A folded product is a call folded by name.

### Read, not unfolded

The first version unfolded a product one step, to `x + (k - 1) * x`, wherever a
`case` or a native looked at it, as for other calls folded by name. That looks
at `x` several times, and since `x` may now be a product too, each level of
`k * (k * (… x))` cost a few times the one below it
([the review](SW-9455-kernel-review.md), F1). Now:

- A reader of the product's head reads `x` by rule E, the head of `k * x` being
  the head of `x`, and unfolds nothing. The machine does it on its own stack.
- What was read and had nothing in it is remembered for the run of the machine
  (`Stack::unread`, at most 4,096 values).
- `k * x` against `k * y` compares `x` with `y` and is done, whatever the answer.
  For `k > 0` the products are equal exactly when those are. Comparing the
  arguments and then the unfolded sums compared different ones twice a level.
- `1 * x` for a stuck call is `x`, without running the definition.
- A product of a stuck call is kept only while `+`'s rules R3 and R4 are on,
  since they are what reads it. The library's `+` always has them.

Steps of the whole check, for `isZero` of a nest of `2 * …` around `a * a`, for
two copies of the nest compared, and for two nests that differ (refused):

| shape | depth | before the change | first version | now |
|---|---|---|---|---|
| `case` | 8 | 10,850 | 163,181,647 | 4,130 |
| | 16 | 1,061,230 | not run | 5,916 |
| | 32 | stopped at 25 s | not run | 8,888 |
| copies | 8 | 7,667 | 12,025,637 | 4,309 |
| | 14 | 106,508 | not run | 4,687 |
| | 56 | stopped at 25 s | not run | 7,333 |
| different | 8 | 161,317 | 106,157,768 | 6,699 |
| | 14 | 8,500,270 | not run | 13,937 |
| | 56 | 19,075,449 | not run | 203,281 |

The refused ones are not linear: the counts there are of the whole check, with
the elaborator's work on a failed proof, and what of it grows was not looked
for. In the kernel alone a `case` takes 89, 169 and 329 steps at depths 16, 32
and 64, and comparing two nests, equal or not, at most 19, 35 and 67, the same
for 2, 3, 5 and 2^64.

Nests 20,000 deep check on a 4 MiB stack. Two definitions' chains of `x + 3 * _`
are refused past about 16,000 levels (E-RESOURCE, "recursed more deeply"): the
unifier compares them on the Rust stack, guarded, and did so before for chains
of `x + x * _`. Before the change such a chain of 3,000 took over 25 s.

### Why not "stuck once forced"

That was the first version, and it refused theorems that are accepted today.
With `two 0` a `decreasing` call that computes to 2:

```
3 * (a * a + two 0) + n = 6 + (3 * (a * a) + n)
2 * (3 * (a * a + two 0)) = 12 + 2 * (3 * (a * a))
```

`a * a + two 0` is stuck once forced, but rule E reads it as `2 + a * a`.
The sum that the definition builds looks at the head of each `x`, so it had the
6 in front. The folded product hid it, and `+`'s native, which takes its first
argument for stuck after `force` alone (gap G9), never found it. Reading `x` by
rule E before keeping the product leaves nothing hidden, so G9 is as wide as it
was: `1 + (a * a + two 0) + n = 3 + (a * a + n)` is refused before and after.

### What was tried against it

Random equalities of sums, products by 0 to 4, `decreasing` calls and stuck
calls, each side a rewriting of the other, bare or under a `match`, a
subtraction or a further sum. Of 3,750, the compiler before the change and
after it refuse the same 33; a build that read `x` only in the walk, and not at
evaluation, lost 10 of the first 750. Of 898 false ones, both refuse all.

## Who meets a folded product

| Where | What it does |
|---|---|
| `native::run_partial`, `Mul` | Decides: `stays_folded` on the forced `x`, then `Outcome::TimesStuck`. |
| `value::run_native`, `reference::unfold_uncounted` | Each reads the product by rule E with its own `force` and unfolding, and adds the `Succ`s (`native::times_stuck`). |
| `native::folds_mul`, `value::is_folded`, `folded_call` | Recognise a folded product. They ask nothing of `x`, which may have been solved since. |
| `case`, `NumCase`, a native's argument (`unfold_for`, `reference::unfold_folded`) | Read it by rule E; stuck on the product if that finds nothing. |
| `nat_add::Walk` (rule E on sums) | Goes into the product and reads `x`; `k * (j + x')` is taken in one step. |
| Conversion (`Stage::Folded`, `Stage::Unfold`, `assign`), both evaluators | `k * x` against `k * y` compares `x` with `y` only; anything else unfolds one step. |
| `tree_scrutinee` | Reads it by rule E. |
| Read-back | Writes `k * x`. `x` is kept as given, so a glued call in it is shown as the call. |
| `unify/structure.rs`, `forced_rules` | `k * x` with `k * y`: unifies `x` with `y`. Anything else: both unfolded one step. |
| `unify/rules.rs`, `plus_rule` | Sees the sum after one step. |
| `omega/quote.rs` | Reads `k * t` as `k` copies, up to the same limits as before. |
| `ring.rs`, `repeated_sum` | Took a folded product already. |
| A running program, natives off | Nothing stays folded. |

## The four questions

1. **An unknown solved later.** `force` does not look into the arguments of a
   stuck call, so `3 * ?a` stays the call after `?a := 2`. Every reader in the
   table unfolds it or reads `x` again, and then finds 6. Before, the value was
   `?a + (?a + ?a)`, stuck in the same way with the same solution to find.
   Tests: `a_product_of_an_unknown_follows_its_solution` (core) and
   `a_multiple_of_an_unknown_waits_for_it` (elab).
2. **Unifying by arguments.** `k * ?a ≟ k * y` gives `?a := y`, which is right
   because `k > 0`: `0 * x` is never folded, and the numbers `k` are compared
   first. The unfolded sums gave the same solution, by their first summands.
   Against anything that is not a product by `k`, both sides unfold.
3. **Against a number, a step at a time.** `k * x` against a number unfolds
   once, to a sum stuck on `x`, and the answer is "different" without counting
   down. `k * x` against `j * x` with `k ≠ j` still takes `min(k, j)` steps, as
   it did for a variable.
4. **Hashes.** A proof that holds a computed type now has `k * xs.length` where
   it had a sum. In the library these are mostly `arithmetic` proofs about a
   number times a call. Of nine files with such proofs, the size of the terms
   changed in Map/Raw, Mod/Sum, Bag/Time, Set/Time and Text/Time, by 5% at
   most and always down, and not in Cost/Cost, List/SortTime, Nat/Digits and
   NonEmptyList/Time. The hashes themselves were not compared, nor other files.

## Now accepted besides

`arithmetic` takes `1000000 * (x + y)` and `1000000 * (x * y)`, which
docs/syntax.md listed as refused.

## Still refused

- `2.pow 40 * (2.pow 40 * n) = 2.pow 80 * n` by `arithmetic`. It was
  E-RESOURCE and is now E-ARITHMETIC ("the number is too large").
- `k * x = j * x` for two different large numbers, which runs out of memory
  before steps (F2 of the review, SW-9480), as it did for a variable `x`.

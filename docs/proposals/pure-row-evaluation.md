# Pure uses of effect-polymorphic code in the checker's evaluator

**Status:** draft 1, 13 December 2026. Ticket SW-6854. Recommends option A
below, a kernel evaluator shortcut, which needs Matt's decision (it adds to
the trusted base) and a Fable review before it is built.

## 1. The problem

The lints recommend `map`, `foldRight`, `sumBy` and the like over hand
recursion. In the checker's evaluator, which `stitchwort test`, `stitchwort
eval`, `run --reference` and proofs by computation use (docs/core.md, "run
body"), a pure use of one of them costs two to three times the hand-written
recursion. SW-6837 rewrote four `Text` helpers as `foldRight` and `map`, and
the `text-split-join` benchmark (`Text.length (Text.join (Text.splitList big
',') ',')` on 10,000 characters) went red. All figures below are measured
with `stitchwort-bench --no-time` (deterministic counts):

| Function, as a fold or map | Extra steps | Extra allocations | Extra peak heap |
|---|---|---|---|
| `Text.splitChars` (`foldRight`, 10,000 characters) | 1,010,088 (about 100 a character) | 630,041 | 14.4 MB |
| `Text.textsOf` (`map`, 2,001 fields) | 374,075 (about 190 a field) | 116,022 | none |
| `Text.charListsOf` (`map`, 2,001 texts) | 374,075 | 156,026 | none |
| all three: `text-split-join` | 1,758,238 (+126%) | 902,089 (+154%) | 14.4 MB (+266%) |
| `Text.foldChars` (`foldRight`), on `Text.fold big 0 (c n => Succ n)` | 750,080 (3.1 times) | 150,017 (2.5 times) | 9.6 MB (6.3 times) |

## 2. Where it goes

`List.map` and `List.foldRight` are effect-polymorphic (`f: a → {e} b`).
Abilities are translated into data before the kernel sees them (docs/core.md,
"Abilities"), so their bodies are written with the row eliminators: each step
is `bindDv d e (f x) (y => bindDv d e (map xs f) (ys => doneD d e [y, ..ys]))`
or close to it. A pure call passes `e := Empty` and `d := Total`, and the
eliminators then reduce to plain application: `bindDv Total Empty c k` unfolds
to `bindIn Empty c k`, which unfolds to `k c`. The runtimes never pay for
this: `crates/rt/src/specialise.rs` (design E of effect-polymorphism.md) makes
an empty-row variant of each such definition. The checker's evaluator runs the
definition as written, two definition unfoldings and a `case` per bind.

To separate the costs, the three functions in `text-split-join` were written
four more ways in a scratch copy of `Text/Basics.sw`, each through a local
`mapP` and `foldRP` of the shape shown:

| Form of `mapP` / `foldRP` | Steps | Allocations | Peak heap |
|---|---|---|---|
| direct recursion (before SW-6837, and after this lane) | 1,392,370 | 586,608 | 5.4 MB |
| pure higher-order (`f: a → b`, no row) | 1,780,459 | 736,634 | 5.4 MB |
| binds written as applied lambdas, `(y => …) (f x)` | 1,936,459 | 802,634 | 7.9 MB |
| `Effect.bindIn Empty` / `doneIn Empty` | 2,330,463 | 1,128,635 | 18.8 MB |
| `Effect.bindDv Total Empty` / `doneD Total Empty` | 2,978,463 | 1,454,635 | 19.0 MB |
| `List.map` / `List.foldRight` (SW-6837) | 3,150,608 | 1,488,697 | 19.8 MB |

So of the 1,758,238 extra steps:

- **the row eliminators, about 1.04 M (59%)**, and nearly all of the extra
  heap: the `bindDv` to `bindIn` to branch unfoldings (1,042,004 steps between
  the applied-lambda and `bindDv` rows);
- **the continuation closures of the binds, about 0.16 M (9%)**;
- **calling `f` through a closure, about 0.39 M (22%)**: the cost of
  higher-order code itself in an interpreter that doesn't inline;
- the rest, about 0.17 M (10%), `List.map`'s own extra arguments (its
  implicit type and row arguments) and the like.

Candidates the brief named, ruled in or out:

- *A closure per element:* in part. `f` is one closure; the binds add one or
  two continuation closures per element (the 9% above).
- *An intermediate list:* no. `charListsOf` maps over the list `Text.join` is
  given, as the recursion did; and the checker's evaluator runs
  `foldRight`'s structural definition, not `List.foldRightLoop` (run bodies are
  for the runtimes only), so there is no reversed copy.
- *`foldRight` holding stack and heap:* not the fold itself. The hand-written
  `splitChars` recursed just as deep. The extra heap comes with the
  eliminators (19.0 MB with them, 7.9 MB with plain lambdas).
- *A native that no longer fires:* not here. The benchmark runs the checker's
  evaluator, which has no text natives; the runtimes' natives were re-pinned
  by SW-6837 and the pins test passed.

## 3. Options

**A. Shortcut the row eliminators at the pure row in the kernel evaluator.**
When the evaluator unfolds `bindIn`, `bindDv`, `doneIn`, `doneD`, `liftIn`,
`liftD` or `widenIn` with all its arguments, and the row argument (and the
divergence argument, where there is one) is the `Empty` (`Total`)
constructor, it returns the branch's result at once: `k c` for a bind, the
last argument for the rest. That is exactly the definition's own reduct
(the `Empty`/`Total` branch, through `bindIn` for `bindDv`), taken in one step
instead of two unfoldings and a `case`, so nothing that is equal changes and
no term or hash moves. `Env::row_glue` already names this set for the
derived time functions. Trusted base: one more native-like rule per
eliminator. A check at binding that each eliminator's definition is the one
the rule was written for (a content-hash pin, as for the text natives) keeps
it from applying to a changed definition.
*Estimated effect* (from the applied-lambda row above, an upper bound on what
the shortcut can reach since it still builds the continuation closures):
`text-split-join` from 3.15 M to about 2.0 to 2.1 M steps (+45 to 50% over
the direct recursion, against +126% now), peak heap from 19.8 MB to about
8 MB. Every pure use of an effect-polymorphic library function in a `test`
or a proof by computation gains the same way.

**B. Use the empty-row variants in the checker's evaluator when a program
runs** (`test`, `eval`, `run --reference`): the variants of
`specialise.rs`, as the runtimes do. Estimated to reach the pure
higher-order row (1.78 M, +28%). But the reference evaluator is the oracle
the machine, the JS and native code are tested against; running it through
the same specialiser as the runtimes would make the differential tests blind
to bugs in that pass. Not recommended.

**C. Inline known lambdas** (`map` given a lambda literal) so that
higher-order code costs what recursion does. The last 28% is this. It is an
optimiser, out of proportion for the checker's evaluator. Not recommended.

Neither A nor B alone brings the `Text` helpers within the benchmark's 10%,
so they stay hand-recursive, with `@[allow "fold"]` and the measured cost
(SW-6854). With A, other library code written with `map` and folds, and
users' tests, become about a third cheaper in steps and far smaller in heap.

## 4. Decision for Matt

**D: build option A (a kernel evaluator shortcut for the effect-row
eliminators at the pure row, pinned by hash, docs/core.md updated, reviewed
by Fable)?** Recommendation: yes. It is the general fix for most of the
gap, results and hashes unchanged, at the cost of a small, checkable
addition to the trusted base.

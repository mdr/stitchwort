# SW-9455: independent review of "a number times anything stuck stays folded"

Reviewed: `123119400d` (kernel), `687c822a9d`, `2cd7e84ebc` (elaborator),
`01832ad61c` (examples, docs), against `f2095fb70b`. Runs are of
`target/release/stitchwort check` on small files, beside a compiler built
without the change (another lane's, of the same afternoon) as the baseline.
No core test was built or run.

## Verdict

**Don't merge as it is; merge once F1 is fixed.** I found nothing against
soundness: no false statement got through, and the new step is a true
equation resting on what the note says it rests on. But the change makes
every `case`, native and comparison that reads a *nest* of products cost
exponentially in the depth of the nest, where it was instant before. A nest
ten or twelve deep hangs.

## Findings

### F1. Reading a nest of folded products is exponential in its depth (confirmed by runs)

```
def isZero (n: Nat): Bool := match n with | 0 => True | Succ _ => False
def f (a: Nat): Bool := isZero (2 * (2 * (2 * … (a * a))))      -- 12 deep
theorem z ∀ (a: Nat): f a = isZero (a * a) := byComputing        -- false
```

| nest | multiplier | this branch | baseline |
|---|---|---|---|
| 6, 7, 8 deep | 2 | 0 s, 1 s, 4 s | 0 s |
| 12 deep | 2 | over 40 s, stopped | 1 s (`E-REFL`) |
| 12, 16 deep | 3 | 3 s, over 12 s | 1 s |
| 14 deep | 5, and `2.pow 64` | over 12 s | 1 s (`E-RESOURCE` for 2^64) |
| 10 deep, innermost `xs.length`; 12 deep, innermost `a` | 2 | over 30 s | 0 s |

A true statement is lost the same way. With `rep n x` defined as `2 * rep m x`
and `rep2` a copy of it, `rep 14 (a * a) = rep2 14 (a * a)` by `byComputing`
is accepted by the baseline in under a second; here depth 10 takes 22 s and
depth 14 was stopped at 30 s. With the multiplier 3 and a `case` on each
side, depth 14 takes 8 s against 0 s. A `decreasing` definition that
multiplies by 3 at each step, twelve steps deep under `5 * …`, hangs
(baseline 0 s). The baseline answered depth 2000 (`3 * rep m x`) in 14 s.

Cause, from a stack sample of the depth-14 run (all of it inside one
`value::force_now` called by `unify::structure::forced_rules`, in `run_on`,
`branch_asked`, `reread_on`) and from the code: a folded product has no cell
for its unfolding, and every reader unfolds it one step to `x + (k - 1) * x`.
Evaluating that sum makes `+` look at `x` twice (the native's read of a
folded argument, then `add`'s own `case`), and `x` is the next product down,
unfolded afresh each time. For `k = 2` the rest is `1 * x`, which is not "`x`
in one step": `stays_folded` refuses it, `mul`'s tree runs, and `x + 0` reads
`x` a third time. Before the change the second factor of a folded product was
a variable, so products never nested. Measured growth is about 4.5 times a
level for 2 and about 2.5 for 3.

What would mend it (not tried): a reader that only wants the head need not
unfold at all, since the head of `k * x` is the head of `x`, which is what
`Walk` already does for a product in a sum's second argument, and
`Walk::start` takes a bare product. `case`, `NumCase` and the natives' reads
could ask `reread` first and treat "nothing read" as stuck. Or keep the
unfolding in a cell, as a glued call does. And return `x` for `1 * x`
directly when `+`'s rules are on.

### F2. `k * t = j * t` for two large numbers takes memory, not steps (confirmed)

`2.pow 64 * xs.length = (2.pow 64 + 1) * xs.length` passed 2 GB in 11 s and
was killed by my cap; with 10^6 and 10^6 + 1 it is refused after 18 s at
1.7 GB. The note lists it as "runs out of steps". It is the old behaviour of
a variable (baseline: `2.pow 64 * n = (2.pow 64 + 1) * n` passes 2 GB in
7 s), now reached by calls too, which used to stop with `E-RESOURCE` in 3 s
at 420 MB. Not new in kind; worth a ticket, since the memory goes before any
limit of the compiler's does.

### F3. Reading for `TimesStuck` starts machines on the Rust stack (argued)

`value::run_native` reads the product with `reread_sum`, that is with `force`
and `unfold_folded`, each a machine of its own, where `AddStuck` reads on the
machine's stack (`read_number`). A folded call in `x` whose unfolding meets
another product nests one Rust-level reading per product, on user input. I
could not reach a depth that shows whether the depth limit catches it: F1
stops every such chain first (a `decreasing` chain of 3,000 and of 100,000
ran out of my 14 s without crashing). Each reading also starts from an empty
`Unread`, so a nest is walked from each level down, which is quadratic
before F1's factor. Both need a second look once F1 is fixed.

### F4. docs/core.md (argued)

- "`1 * x` … is `x`, in one step": it is `mul`'s tree and then `x + 0`, which
  reads `x` (part of F1).
- "Evaluation reads `x` by rule E before it keeps the product", and
  `folds_mul`'s comment "in the kernel no `Zero` or `Succ` is hidden in the
  call": true only while `+`'s rules are on. `stays_folded` doesn't ask for
  `nat_add_rule`, and `Sum::of` returns `None` without it, so with natives on
  and the rules off `k * two 0` is kept with its number inside. Sound, since
  readers unfold; the text should say so or `stays_folded` should ask.
- Neither the "Numbers with unknowns" paragraph nor rule E says what a nest
  costs. After the fix it should.
- The rest I checked and found true: the rule E sentence, "Any other `k * t`
  still unfolds `k` times" (`k * (j + x)` below 2^21), the natives' paragraph.

## The seven questions

1. **Soundness: held.** Every equation the change adds is true of `Nat.mul`
   and `Nat.add`, and a folded product is only ever stuck or unfolded, never
   taken for a constructor. Refused, as they should be: 12 false equations
   by `byComputing` (products against other products, numbers, `two 0` read
   through, `k = 1`, 2^64); 4 false `arithmetic` goals; `()` for
   `3 * xs.length = 0`, `2.pow 64 * xs.length = 0`, `1 * (a * a) = 0`,
   `3 * (a * a + two 0) = 6`, `3 * xs.length = 3 * ys.length`, and for a
   product of an unknown solved later (`3 * mk byComputing = 6`); a `match`
   on `V (3 * xs.length)`, `V (2.pow 64 * xs.length)` or `V (1 * xs.length)`
   leaving out either arm (`E-INDEX-STUCK`), and on `V (3 * (a * a + two 0))`
   leaving out `VCons`; `3 * sec = 15` for an `opaque def sec`. Accepted, as
   they should be: `()` for `… = 5` in the two cases where the product is 6
   or more, the `VNil` arm left out where the index is `6 + …`, `0 * x`, a
   product under a lambda mapped over a list, `-`, `≤`, `==` and `/` on
   products. Budget errors inside the reading propagate as errors.
2. **The step: held (argued).** `k * (j + x') = k·j + k * x'` needs `mul`'s
   two equations, R2, R3 (for `k = 1`) and R4. `Sum::of` takes a product only
   if `nat_add_rule` is bound, and `folds_mul` only for the definition the
   `Mul` native is bound to (one binding, refused twice), with exactly two
   applied arguments, a number first, natives on, no program running. A
   user's definition or a partial call can't match.
3. **The two evaluators: not tested by me.** Both call the one `Walk` and
   `times_stuck`; plain mode never runs natives, so never folds. I ran no
   differential test.
4. **Completeness: held, apart from F1.** 31 true statements of my own and
   10 built to fall into gap G9 (`2 * (a * a + two 0) = (a * a + two 0) +
   (a * a + two 0)` and kin) are accepted or refused exactly as by the
   baseline, but for two with 2^64 that the baseline ran out of depth on.
   `2 * (3 * t) = 6 * t` and `4 * t = 2 * t + 2 * t` are refused by both.
5. **Cost:** F1, F2, F3. One good result: a sum 3,000 deep inside one
   product, with `two 0` at its bottom, times 3 and times 2^64, is read in
   3 s (785 MB); the baseline ran out of depth at 200.
6. **docs/core.md:** F4.
7. **The elaborator: held.** `arithmetic` still writes a reflective proof
   that the kernel checks, so a wrong reading can only refuse; the false
   goals above are refused and the examples' goals accepted.
   `multiple_waits`, `LARGE_MULTIPLE` and `Built` guarded against `k * ?x`
   unfolding `k` times, which no longer happens: `(2.pow 64 - 1) * (2.pow 64
   - 1)` is computed at once.

## Not looked at

- No core test built or run; `folded_products.rs` was read only by name.
- The reference evaluator and natives off, except by reading the code.
- Erased arguments, proof marks, natives toggled between making and reading.
- `unify/structure.rs`, `unify/rules.rs`, `ring.rs` and the hash snapshots.
- The note's random comparison was not repeated; `Mul`'s pin taken on trust.

# SW-5565 review: cost bounds stage 3 (higher-order time functions, `O` bounds)

Independent review of `lane/SW-5565` (commits `5e138109f`, `6ef8d461b`, `3e86324b8`), 2 Dec
2026, Opus paper lane. Read: the full diff, `docs/proposals/cost-bounds.md` §9,
`crates/rt/src/specialise.rs`, `std/core/Effect.sw`. Probes were run with the lane's release
binary on a scratch project (single namespaces); no builds, no tests.

**Verdict: merge after fixes.** The kernel-facing part is sound as far as it is reachable
today, and the std statements say what their names say. One user-visible problem must be
fixed first: hover and `stitchwort doc` drop the `where` entries that fix a parameter, so a
linear function can be shown as "time O(1), proved" (problem P1, reproduced). Two small
hardening fixes in `time.rs` (P2, P3) close under-count paths that are unreachable today only
by accident.

## 1. Kernel terms

**1a. Skipping `bindIn`/`bindDv`/`doneIn` as no call: sound, with one wrong entry (P2).**
The runtimes do this: `crates/rt/src/specialise.rs:1-35` (module doc) makes an empty-row
variant of every definition called with `Empty` for its row parameters, inlining "a small
non-recursive definition that is a single case on a row parameter" (`bindIn Empty c k` is
`k c`, `doneIn Empty v` is `v`), shared by the machine and JS (`crates/js/src/codegen.rs:86,
289, 388`, `crates/js/src/expr.rs:235, 571`). The std definitions agree at the pure row
(`std/core/Effect.sw:213-251, 349-362`): `doneIn Empty v = v`, `bindIn Empty c k = k c`,
`liftIn Empty v = Done v` (a constructor, so free), `widenIn Empty m c = c`, `doneD Total =
doneIn`, `bindDv Total = bindIn`, `liftD Total c = c`.

- **Problem (P2): `lowerIn` is not free at the empty row.** `Effect.lowerIn | Empty, c =>
  runPure c` (`Effect.sw:228-230`): it calls `runPure`. `Env::row_glue`
  (`crates/core/src/env.rs:112-118`) lists `LowerIn` under `RowGlue::Last`, so the derivation
  charges only `cost(c)`, while the counter (which still evaluates `lowerIn`'s body) counts
  the `runPure` call, and so does the runtime after inlining. Under-count by one per
  `lowerIn`, and the counter and generator drift. `lowerIn` only appears where a handler's
  remaining row is `{e}`, and every handler is refused today (probe: `Fail.orElse 0 (() => n
  + 1)` gives `E-NO-TIME` "it calls `Effect.foldCompD` … it matches on its effect row `d`"),
  so nothing is wrong now; but the refusal is incidental. Fix: drop `LowerIn` from the list
  (`lowerIn` then is an ordinary callee that matches on its row, which `pure_rows` refuses).
- **Question: generic fallback.** `Specialiser::empty_body` returns `None` on
  `Fail::Unsupported` (`specialise.rs:209-224`; also `FUEL`, `MAX_NESTING`), and the backends
  then call the generic code, where each `bindIn` is a real call. Each counted call's body
  makes a bounded number of glue calls, so every `O` bound still holds, but an exact `=`
  theorem then under-states the runtime by a constant factor. Worth one sentence in
  docs/syntax.md "Time functions": "the count is the specialised one; code the specialiser
  can't specialise makes at most a constant factor more calls".
- **Over-count, safe direction:** the variant drops a `bindIn`'s computation when its
  variable is unused (`specialise.rs` step 3, "dropping one nothing uses"), while the
  derivation's `let x := comp; body` charges it. Fine for upper bounds; exact theorems are
  about the strict count, which is the documented unit.

**1b. Counter and generator agree: sound at the pure row, except `lowerIn` (P2).** Both read
the one predicate `Env::row_glue` (`reference.rs:198`, `time.rs:275, 872`), and at the pure
row the counter's evaluation of each glue body makes no counted call (checked above: each
body is a constructor, its last argument, or an application of the `next` lambda), so they
agree. The one exception is `lowerIn`'s `runPure`. `RowGlue::Last` also charges only the last
argument; for `widenIn` the `m` argument is evaluated by a strict counter and not charged by
the generator (again only in handler code).

**1c. Can the generator produce an accepted, under-counting time function?** Not on any
input I could build. The paths below are under-counts that depend on refusals elsewhere:

- `row_glue_cost` never checks that the row argument is `Empty` (and the divergence index
  `Total`) after `pure_rows`. At a non-empty row, `bindIn (Ops …) c k` is `bind c k` and
  `widenIn (Ops …) m c` is `translate m c`, both real work, which `RowGlue` treats as free.
  Today such terms only occur inside handlers (refused), and a `Bind` at a non-empty row
  builds `let x: a := c` with `c: Comp …`, which the kernel rejects. `doneD MayDiverge row v`
  is `now v` (a call). Partial definitions are refused (probes: `loop.time` for a
  `{Partial}` recursion: "applies `Effect.pfix` …"; `once (n): {Partial} Nat := n + 1`:
  "applies `Effect.now` …"), again incidentally.
- `row_glue_cost` picks `args[n-2]`, `args[n-1]` and `args.last()` without checking `n`
  against the arity (`time.rs` `row_glue_cost`, `RowGlue::Last` arm). An over-applied
  `doneIn [Nat → Nat] Empty g 5` would be charged `cost(5)` = 0, missing the call of `g`.
  The elaborator can't produce it today (at an abstract row `CompIn e (A → B)` isn't a
  function type), but nothing in `time.rs` says so.

**Fix (P3):** in `row_glue_cost`, refuse unless `args.len()` equals the eliminator's arity
and the row argument is `Empty` (the divergence argument `Total`); charge every explicit
non-row argument for `Last`. A dozen lines, and the refusals stop depending on `foldCompD`
and `pfix` happening to be unsupported.

Other parts of the derivation checked and sound: `pure_rows`'s de Bruijn arithmetic for
binders (`at = 0, k_end = pos`; cost binders `at = pos - n`) and body (`at = c`);
`Term::replace_free` refusing a row used as a scrutinee; function-parameter types rewritten
to the pure row, so `List.map.time` only takes a pure `f`; a lambda's cost is its body's cost
under the same binders, and a call of anything that isn't the definition's own function
parameter or a lambda is refused (`cost_function`, "isn't a lambda or its own parameter").

## 2. Statements

- **`Cost.O`** (`std/Cost/Cost.sw:20`), `∃ c d, ∀ x, t x ≤ c * g x + d`: **sound**. It is
  the standard Nat form with an additive constant instead of a threshold: equivalent to
  `∃ c N, ∀ x ≥ N, t x ≤ c * g x` for one Nat argument whenever `g` is eventually ≥ 1, and
  uniform over all inputs on several-argument domains, where "eventually" has no single
  meaning. Consequence worth a doc line: `O(0)` and `O(1)` coincide (bounded), and `O(n * m)`
  forces `t` to be bounded when `m = 0` (a nested loop that walks `n` when `m = 0` is not
  `O(n * m)`, which is the strict reading).
- **`ofLe`, `ofPointwise`, `refl`, `const`, `trans`, `mono`, `add`, `addSum`, `addMax`,
  `scale`, `unscale`, `compose`**: each says what its name and doc say; none is vacuous.
  `addMax` gives `O(max f g)`, as strong as `O(f + g)`. `unscale` holds for every `k`,
  `k = 0` included.
- **`comp`**: the monotonicity premise is needed and stated right (`∀ a b, a ≤ b → g a ≤ g
  b`). Counterexample without it: `g a = if a even then a else 0`, `small y = 2y`, `large y =
  2y + 1`, `t y = 2y`: `t ∈ O(g ∘ small)` but `g ∘ large = 0`. **Problem (minor, P5):** the
  file's header says "`Cost.comp` for a monotone size map"; the monotone one is `g`, and the
  sizes are only ordered. Also `compose` and `comp` side by side are easy to confuse;
  `Cost.enlarge` or `Cost.monoSize` would say what `comp` does.
- **`List.mapTimeIs`, `filterStepTimeIs`, `filterTimeIs`, `foldLeftTimeAtMost`**: sound,
  exact or as named. `foldLeftTimeAtMost`'s premise is uniform over every accumulator (fine,
  and satisfiable; not usable for a fold whose step grows with the accumulator, which the
  name doesn't claim).
- **Problem (minor, P6): `List.foldLeftTimeIs` is the constant-cost case** (`fTime := acc x
  => k`), while `List.mapTimeIs` is the general exact count and `List.mapTimeConstant` the
  constant one. A reader will expect `foldLeftTimeIs` to be the general count. Rename it to
  `List.foldLeftTimeConstant` (hashes are added-only, so it's free now).
- **`Nat.log2`, `Nat.log2Mono`, `Nat.bitLengthMono`**: sound; no existing `Nat.log2` or
  floor-log in std (only `ceilLog2`).
- **Pilot** (`cost-pilot/src/Lists.sw`): `revNaiveQuadratic`, `reverseLinear` sound.
  `mapLinear ∀ (k)` is true and its doc is accurate, but its constants depend on `k` (`k` is
  outside the `∃ c d`), so it's weaker than "map is `O(k · n)`". The uniform statement is
  already expressible, because `g` may name `fTime`: `List.map.time ∈ O (xs.sumBy fTime + n)
  where n := xs.length`, `c = 1, d = 1` from `mapTimeIs`. Suggest adding it to std as the
  headline map bound (follow-up).

## 3. The `∈ O(…) where` elaboration

- **Quantifies over all arguments: sound.** `bounded` (`crates/elab/src/cost.rs:153-180`)
  walks every explicit parameter of `t` (cost parameters included), and every one not fixed
  is a component of the nested pair; both lambdas bind them by `let`s of the projections
  (`cost.rs:221-271`). A later implicit is refused, as is a dependent parameter type.
  Leading implicits are outside the `∃ c d` (constants may depend on the element type:
  formally weaker than uniform, harmless for time functions, which can't inspect a type).
- **Problem (P1, fix before merge): a fixed parameter is invisible in hover and `doc`.**
  `bound_line` (`crates/driver/src/cost_bounds.rs:62-81`) prints only the `let`s of the
  bound; a fixed argument sits in the call lambda and is never shown. Reproduced:

  ```
  def app: (xs ys: List Nat) → List Nat
    | [], ys => ys
    | [x, ..rest], ys => [x, ..app rest ys]
  theorem appTimeNil ∀ (ys: List Nat): app.time [] ys = 1 := byComputing
  theorem appConstant: app.time ∈ O (1) where xs := [] :=
    Cost.ofLe _ _ 0 1 (ys => arithmetic [appTimeNil ys])
  ```

  `stitchwort doc Probe.D.app` prints `time O(1), proved` for a linear function. The same
  happens for `where fTime := x => k` on a higher-order function. Fix: print each fixed
  argument as well (`time O(1), xs = [], proved`, or "when xs = []"), reading the call's
  arguments that aren't the argument variables.
- **Gap (P4): a bound under an explicit `∀` is never shown.** `bound_line` only strips
  implicit `Pi`s (`cost_bounds.rs:39`), so the pilot's `mapLinear ∀ (k: Nat)` gives no line.
  Not misleading, but the docs say every proved bound is shown. Either show it ("for every
  k") or say so in docs/syntax.md.
- **A `where` entry that fixes a parameter** works by name: a size named like a parameter
  fixes it. The statement text is honest (the entry is written there), so with P1 fixed this
  is acceptable. A name clash that would silently turn a size into a fixing (`take (n: Nat)
  (xs)` with `where n := xs.length`) fails instead, since a fixed value is checked outside the
  arguments (`cost.rs:170`) and `xs` is then unknown. The error is confusing ("unknown name
  `xs`"), not wrong.
- Minor: the message at `cost.rs:158` says "only its leading parameters may be implicit or
  `auto`", but a leading `auto` is refused too (`infer_big_o` peels only `Icit::Implicit`).
  `E-NO-TIME`'s note (`time.rs:1040`) still says "a pure, first-order definition", and the
  `pure_rows` refusal says "effect row `d`" for a divergence index.

## 4. Scope (D3688)

**Sound: nothing a user could write is accepted less.** `where` after a theorem's
statement was a parse error before (`ends_blocks` stops the result type at `where`, and
`body` then wants `:=`); now it parses, and is `E-PARSE` with a better message only when the
statement isn't `… ∈ O(…)`. `time.rs` drops a refusal (higher-order definitions) and adds
one (a definition that matches on its row or divergence index). The new one only reaches
std's effect internals: programs can't name `Effect.doneIn` (`E-STD-INTERNAL`, probed with
both binaries), and handler code was refused on `main` as well, by a different reason
(probe `useOrElse`: `main` says "applies `Effect.foldD` …", the lane says "matches on its
effect row `d`"). The self-hosted formatter's change is a test only
(`tools/fmt/src/Fmt/Tests/Slice6a.sw`): it refuses a construct that didn't exist, outside
every slice, as the formatter rule requires; no acceptance theorem or must-accept file is
touched.

## 5. Grammar

**Sound, no ambiguity.** Sizes are parsed only for `theorem`, only straight after the result
type (`declarations.rs:344`), and before `:=` or arms. Every other `where` is elsewhere:
`ability … where` (`parser.rs:2263`), and a `where` after a body or arms stays `E-WHERE`
(`declarations.rs:518`, `728`). Instances and records don't use `where`; there is no
let-where. A size's value is `expr_inline`, ended by `,` or `:=`; a lambda value (`fTime :=
x => k :=`) is covered by the formatter golden test. One gap: the lowering checks for `∈`
with an application on the right but not that the head is `O`, so `f.time ∈ S (n) where n
:= xs.length` reaches the elaborator as ordinary membership and fails on the unbound `xs`.
Cheap to name in the error.

## 6. The lane's questions for Matt

- **`O(n)` printed as `O (n * n)`: keep the formatter's general rule.** Special-casing one
  name in both formatters (they must stay the same) costs more than the space; hover's prose
  "time O(n * n)" may stay unspaced.
- **Products with `*`: yes.** `·` is refused everywhere and `^` isn't an operator; one
  spelling for one operation.
- **tools/fmt scope: keep the construct outside the slices for now.** It is not a
  narrowing; bringing it in is a scope call for later, once bounds are common in std.

## Fixes, in order

1. **P1** hover/doc: show fixed parameters in the bound's line (`cost_bounds.rs`), with a
   test on `where xs := []` or `fTime := x => k`. Before merge.
2. **P2** drop `LowerIn` from `Env::row_glue` (`env.rs:115`). **P3** `row_glue_cost`:
   exact arity, row `Empty` and divergence `Total`, else refuse; `Last` charges all explicit
   non-row arguments. Small; before merge if the lane is resumed anyway, else a follow-up.
3. **P4** show bounds under an explicit `∀`, or document that they aren't shown.
4. **P6** rename `List.foldLeftTimeIs` to `List.foldLeftTimeConstant`; **P5** fix `Cost.sw`'s
   header wording for `comp` (consider renaming).
5. Messages: `cost.rs:158` (`auto`), `time.rs:1040` (first-order), "effect row `d`".
6. Audit: the named-function shapes pass `(k => 2)` by hand; pass `CostAuditShapes.bump.time`
   instead, to test the doc's claim that `g.time` as the cost gives the composed count, and
   add a pass-through shape (`def mapWith (f) xs := xs.map f`), which exercises `cost_var`
   forwarding.

## Not covered by the lane (to file)

- §9's stage 3 row says "function and dictionary parameters"; dictionary methods are still
  refused ("one from data, a dictionary's method").
- A uniform map bound in std: `List.map.time ∈ O (xs.sumBy fTime + n)`.
- A definition with arms needs its parameters named in its type for a bound (`revNaive`'s
  signature changed to `(xs: List a) → List a`); a bound could name arm parameters by
  position, or the docs keep saying so (they do).

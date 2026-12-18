# SW-7256: handler removal, stage 1's "first hour"

18 December 2026, Opus, a paper lane. It answers the questions
`docs/proposals/handler-removal.md` (SW-7247) left for stage 1's first
hour (§11, "Limits"), and why December's specialiser gave the parsers
nothing (§1). Read-only: the main checkout's release binary of this
evening, `STITCHWORT_DUMP_IR`, and the code of `crates/rt` on `main` at
`ca6e01e698`. The probes are in `docs/reviews/SW-7256-probes/`.

## Summary

| Question | Answer | Stage 1 |
|---|---|---|
| 1. Is a lambda's body recognisable as a computation in the IR? | Not always from its shape. The type is known at lowering and dropped. But the design doesn't need it for correctness, only to keep twins of value lambdas from being made | One wording change to §2.6, a leaf classifier, and an arity check in `%applyDirect` |
| 2. Do inlined copies of one handler keep one lambda identity? | Yes. Inlining never copies a lambda; both `Parse.run` sites in a probe show `λ10 dispatch` and `λ8` | Design unchanged |
| 3. Why did the specialiser leave `each` generic? | The recursive call that passes the closure on sits inside the bind's continuation lambda. The specialiser's analyses don't look into lambda bodies, so the copy it makes captures the closure again, is judged worse, and is dropped. The design note's explanation is slightly off | Independent of handler removal. Worth about 5% on its own (measured on a probe). Candidate lane A |
| 4. Other contradictions | `%EffectBind(v6, v7)` on let-bound variables in row-generic std code; the handled computation is an inlined body, not a known call; `optimize` has no entry point for a subset; `dead_params` and captures; `Forwards` is a ready input | Four small changes to the design (below) |
| Found on the way | `opt.rs` has no rules for `%EffectBind`. A redundant nested bind costs about 845 instructions per round (measured) | Candidate lane B, independent of handler removal |

## 1. Is a lambda's body recognisable as a computation?

**Not from its shape alone.** In the erased IR, a lambda is its params,
captures, body and a `dispatch` flag (`crates/rt/src/ir.rs:332`). No
type is kept. Among the Day 18 parser and the `Std.Parse` functions it
reaches (dumps of `Aoc.Year2020.Day18.*` and `Std.Parse.*`, `Std.List.find*`
and `Std.NonEmptyList.find*`, 1,856 and 1,988 lines), the leaves of a
lambda body fall into three kinds:

- **Positively a computation**: a constructor of `Comp` (`Done(…)`,
  `Call(…)`, known by `TypeId`, `Shapes::done`/`call` in
  `lower.rs`), `%EffectBind`, any `%EffectFold*`, and `%EffectTranslate`.
  Examples: `operand`'s `λ82` and `λ84`, and `chain`'s `λ87`. Every parser
  literal in Day 18 is of this kind.
- **Positively a value**: a constructor of another type, a literal, a
  native other than the effect ones, or a partial application.
  `%EffectRunPure` belongs here too: it gives a value.
- **Undecided by shape**:
  - a call of a global: `Precedence.expression`'s `λ89 = level(v0, c0)`,
    `recursiveFuel`'s `λ52 = Std.Parse.recursiveFuel(c0, c1)`, and
    `oneOfFrom`'s `λ38` arm `Std.Parse.oneOfFrom(c0, c1)`;
  - an apply of an unknown function: `oneOfFrom`'s `Nil => apply
    v0(UnitValue)`, and every forwarding continuation `λ26 … λ31 = apply
    c0(v0)`;
  - a constant: `p.sw`'s `λ9`, whose body is `Probe.main.%match1`, a
    constant that is `Done(UnitValue)`;
  - a variable.

**Row-generic code is mixed until its row is known.** `Std.List.find`'s
continuation `λ5` ends in `match c1: Effects { Empty => v1; Ops =>
Done(v1) }` (and `%Effect.now(v1)` when it may diverge). The same lambda
is a value at the empty row and a computation at any other. Its copy
`Std.List.find[13]` keeps the row tests, because the specialiser doesn't
copy for the constant rows `Ops` and `Total`. They are enums with no
fields, so no "shape" in `Simp::shape` (`opt.rs:1866`).

**Where the information is lost.** At lowering. `lower.rs:1280` (`fn
lambda`) has the kernel term, but `Lambda` records no type. For globals,
erasure already computes one such fact from the type,
`DefShape::partial` (a result of `Delay`, `erasure.rs`); there is no
`comp` counterpart. A lambda's codomain would need inferring at lowering,
which lowering doesn't do.

**Why the design doesn't need it for correctness.** T is driven from
computation positions: the handle site, then the continuations of binds.
In such a position the typing guarantees a computation, whatever its
shape, so T meets an undecided leaf only where it must be a computation.
It can always translate one, as a direct call of a twin or a residual
fold. The one place the pass *chooses* is §2.6: whether to give a closure
built in twin code a direct entry. That entry is used only by
`%applyDirect` in a computation position. At full arity, the lambda's
body is then a computation by typing. So a direct entry on a value lambda
is dead code, never wrong code, provided `%applyDirect` checks arity.

**Consequences for stage 1 (change needed, small):**

- §2.6's "a closure whose body `T` can translate" becomes: a closure whose
  lambda is *not positively a value*. Add a leaf classifier in
  `direct.rs` (three ways, as above), with globals classified by a
  fixpoint over the call graph from their leaves. Lambdas classified
  undecided get a direct entry, which costs only budget. Lambdas
  classified value don't.
- `%applyDirect` takes the direct entry only when the number of arguments
  equals the lambda's `params`. Otherwise it falls back, as for a closure
  without an entry. Thunks are one-parameter lambdas applied to
  `UnitValue`, so parsers always match. A curried two-parameter lambda
  applied to one argument must not take the entry.
- Twins of row-generic functions must put the row constants in and run
  known-constructor *before* T. §2.7 says the pass reuses the
  empty-row inliner; this confirms that step is needed, not optional (see
  4a).
- A type-derived flag (a `comp` field on `DefShape`, and a lambda's
  codomain recorded at lowering) is possible later. It would only sharpen
  the classifier, and isn't needed for stage 1.

## 2. One lambda identity per handler across inlined sites

**Yes.** `opt.rs` inlines by renaming slots in a copy of the callee's
*expression* (`Renamer`, `opt.rs:849`). A closure in it is
`Expr::Closure(LambdaId, captures)`, and the lambda's body stays in
`Program::lambdas`, untouched. Only three places create lambdas:
lowering (`lower.rs:1307`), the codec, and `Simp::closure`
(`opt.rs:2460`). The last makes a new lambda only when a closure
*captures a constant*. It is memoised by (lambda, constants)
(`Cx::specialised`), so equal constants share one copy.

On the probe `two.sw` (two `Parse.run` sites in one `main`, with
different parsers), both sites read:

```text
let v3 = %EffectRunPure(%EffectFoldStateComp(λ8(v0, v1) => Ok(v0), λ10 dispatch(v0, v1, v2, v3) => …
…
let v4 = %EffectRunPure(%EffectFoldStateComp(λ8(v0, v1) => Ok(v0), λ10 dispatch(v0, v1, v2, v3) => …
```

The inner `optional` folds read `λ23 dispatch[c0 = v0]` at all six of
their inlined copies (`two.out` lines 24, 85, 147, 324, 385 and 447). In
Day 18, `runFrom`'s `λ19 dispatch` is the same in `Std.Parse.run`,
`runFrom` and `eachLine`, and the forwarding `λ35 dispatch[c0 = mark]` is
the same in `oneOfFrom`, `manyFrom` and `chain`'s inlined body.

**Consequences for stage 1 (design unchanged):**

- Keying a convention by its dispatch `LambdaId` (§2.2) gives one set of
  twins for every `Parse.run` in a program, as the design assumes.
  `runFrom`'s dispatch captures nothing, so its `env` is empty.
- A handler whose dispatch captures a *constant* at one site gets a
  separate lambda there, so it becomes a separate convention: correct,
  just more twins. Nothing in the parsers does this.
- Per-site code still exists. Inlining puts the handled computation's
  body at each site: `Two.numbers` holds three nested copies of `many`'s
  round. T translates that code once per site. §4's "per handler, not per
  call site" holds for twins of globals and lambdas. The inlined code at
  a handle site is per site, as it already is today.

## 3. Why December's specialiser leaves `each` generic

**The design note's account (§1) is slightly off.** In `p.sw`, `each`
lowers to:

```text
fn Probe.each(v0, v1) =
  match v0: List {
    Nil => Done(UnitValue)
    Cons(head: v2, tail: v3) =>
      %EffectBind(apply v1(v2), λ4[c0 = v3, c1 = v1](v0) => Probe.each(c0, c1))
  }
```

The apply of `f` is in the bind's *first operand*, an ordinary
position. What sits inside the continuation is the **recursive call that
passes `f` on**, as a capture (`c1`), not as a parameter. The
specialiser *does* make a copy. `Probe.each[0]` is in the dump, with
`f`'s body in place of `apply v1(v2)`. But the call in `main` stays
`Probe.each(…, λ10)`, and the copy is never used:

```text
fn Probe.each[0](v0) =
  …
      %EffectBind(%EffectBind(Call(L(%bump(v1)), done-k), λ9 => Probe.main.%match1),
        λ4[c0 = v2, c1 = λ10(v0) => …](v0) => Probe.each(c0, c1))   -- generic again, λ10 rebuilt
```

**The code path.** Every analysis the specialiser uses walks an
expression's `children` (`opt.rs:2810`), which for a `Closure` are its
captures, never the lambda's body:

1. `Simp::specialise` takes `recursive = calls(&body.expr, i)`
   (`opt.rs:1989`, again at `2068`). `calls` doesn't look into lambdas,
   so `each` counts as *not recursive*. That is unlike `Cx::recursive`
   (`opt.rs:480`), which does look into lambdas (SW-253) and decides
   inlining.
2. Not recursive, so the argument is taken under the `exploited` rule,
   and the copy isn't `plain` (`opt.rs:2087`). It is therefore checked
   against cost and ownership after it's made.
3. `redirect` (`opt.rs:2513`, called at `2119`) rewrites only `Call(g,
   …)`s whose argument at the known position is `Local(k)`. The self-call
   is in `λ4`'s body (out of reach) and passes `Captured(1)` (no match).
   So the copy keeps calling the generic `each`, and the substitution
   puts the closure *into `λ4`'s captures*. The copy now builds `λ10`
   once per round.
4. `own.builds(&body.expr) > own_before` (`opt.rs:2207`) sees that, and
   the copy goes into `worse` (`2209`). The call keeps the original.

The same thing happens in the parser. `Std.Parse.pick` calls the generic
`Std.NonEmptyList.find(Ops, Total, v0, λ68)`. The copies
`NonEmptyList.find[12]` and `List.find[13]`, made for `λ68`, are dropped
for the same reason: the recursion is in the continuation `λ5`/`λ9`, with
`c3 = λ68` rebuilt per element. So **every effectful recursive function
whose self-call follows an operation** (nearly all of them: the
continuation is where "the rest" lives) is out of the specialiser's
reach. So is a pure function that recurses inside a lambda, such as
`children.map (c => go f c)`.

**The change that would let it specialise.** Make the analyses see
through closures that a function builds and that capture the known
parameter:

- `calls`/`fixed`/`only_applied`/`Own::builds` follow `Closure(l, caps)`
  into `lambdas[l]`. Inside, `Captured(j)` stands for `caps[j]`, so
  "is the parameter" means `caps[j]` is `Local(k)`.
- `redirect` gives each such lambda a copy, with the known captures
  dropped (the shape put in, as in `Simp::closure`) and the self-calls
  redirected to the copy. In the copy of `each`, `λ4` becomes
  `λ4'[c0 = v2] => each[0](c0)`, and no closure is built for `f`.
- The cost check then passes, since the copy builds fewer closures, not
  more.

It is **independent of handler removal**: it touches only `opt.rs` and
helps effectful code under any handler, and pure code. It could land
first and be measured on its own. After handler removal, code under a
convention doesn't need it: in a twin the continuation is inlined, so
the self-call is on an ordinary line. §1's sentence about twins stands,
with one addition for stage 5: `%applyDirect` of a known closure must
count as an apply in `only_applied`, `exploited` and `cost_of`, and
`Simp::apply` must turn it into a call of `λ!C`.

**A prediction from a hand probe** (`spec.sw`, `spec_known.sw`;
`run --native`, two runs each, `nice -n 15`, start-up of 0.76 G taken
off). Two million rounds of one `bump` under a state handler:

| Version | instructions, net | IR |
|---|---:|---|
| `loop n f`, generic (today) | 8.77 G | `%EffectBind(apply v1(v2), λ0[…, c1 = v1] => loop(c0, c1))` |
| what lane A would make (`loopKnown`, `f` as a known global) | 8.36 G | `%EffectBind(%EffectBind(Call(bump), λ3 => Done), λ4[c0] => loopKnown(c0))` |
| one bind a round (`loopBump`) | 6.67 G | `%EffectBind(Call(bump), λ0[c0] => loopBump(c0))` |

Lane A alone is worth **4.7%** on this loop **[measured]**: an apply and
a closure per round, of about 4,400 instructions. On the parsers it is
probably smaller still, since a parser's round does several operations
**[estimated]**. The bigger number in the table is lane B's.

## 4. What else the code says about the design

**(a) Row-generic std code binds computations to variables (§2.4, §2.7:
change needed).** `List.find` and its copies read:

```text
let v6 = Call(L(%literal(…)), done-k)     -- the test, a computation
let v7 = λ9[…] => …                       -- the continuation
match v1: Divergence { Total => match v0: Effects {
    Empty => if v6 then … else …           -- v6 as a Bool, at the empty row
    Ops   => %EffectBind(v6, v7) } … }
```

By §2.4's table, `%EffectBind(variable, variable)` is "anything else":
a residual fold. That would put `pick`'s every test (`operator`, Day
18's hot path) through the runtime. The twin must first put the row
constants in and prune the dead arms, then substitute let-bound
computations and closures that are used once. Add a T rule: a `Local`
bound by an enclosing `let` to a computation or a closure literal is T
of that expression. This is sound, because the IR is pure. Alternatively,
run `optimize` on the row-substituted body before T.

**(b) The handled computation is an inlined body, not "a known call or
closure" (§2.1: wording).** At `two.sw`'s first site it is `{ let v3 =
λ32 …; %EffectBind(Call(L(%mark(…))), λ29[c0 = v3] => …) }`. At the
second it is `numbers`' inlined bind. In Day 18's `eachLine` it is
`%EffectBind(apply c0(UnitValue), λ57 …)`. §2.4's rules cover all of
these. Only the sentence in §2.1 overstates what `optimize` leaves.

**(c) `optimize` is whole-program, with its caches local to one run
(§2.1: change needed, implementation).** `optimize` (`opt.rs:112`) builds
a `Cx` (copies cache, `specialised` lambdas, budget, inline tables),
simplifies everything, and drops it. "Twins go through `optimize` again
(only the new and changed bodies)" needs an entry point that simplifies
a given set of globals and lambdas with a `Cx` kept from the first run,
or returned by it. Running all of `optimize` a second time would
re-simplify the whole program (start-up time, which §4 measures) and
reset the copy budget, so copies could be made twice.

**(d) `dead_params` erases captures by the lambda's own body (§2.6: a
note for the second lane).** It runs after `direct` and makes a capture
that the lambda never reads `Erased` (`dead_params.rs`, "Captures too").
A closure with two entries shares one capture list. The reads must be
taken over both bodies, or a capture that only one entry reads could be
erased. Today a twin reads no more captures than its original, since T
adds `env` and `s` as arguments, not captures. So this is a guard to
keep, not a bug to fix.

**(e) Inner handlers' clause kinds are already recorded (§2.8:
simplification).** `optional`'s fold is `%EffectFoldForwarding(erased,
ret, dispatch, "06a00000a00010a00020u00030a00040a00050------------|",
c)`. The text (`effect.rs:632`) marks which clauses re-perform their own
operation: six here, then `-` for `stop` and `fatal`, and `|` for the
skipped generated forward. The pass can read "Forward of the same
operation" from it instead of matching the clause bodies, which in the
IR are `%EffectBind(Call(L(%span(v3)), done-k), λ26[c0 = k] => apply
c0(v0))`. The `stop` clause performs `reset` and then returns `None`:
Abort, as §2.8 expects.

**(f) Confirmed as the design says.** The pass goes between `optimize`
and `sums` in `lower_roots` (`lower.rs:227`). `runFrom` is
`%EffectRunPure(%EffectFoldStateComp(ret, dispatch, c))` applied to the
initial state, with Tail arms ending in `apply v2(value, state)` (the
jump) and `stop`/`fatal` never resuming. The return lambda takes value
and state. JavaScript has its own lowering.

## Candidate lanes

**A. The specialiser sees through the closures a function builds** (§3
above). `opt.rs` only: `calls`, `fixed`, `only_applied`, `Own::builds`
and `redirect`, made lambda-aware. Independent of handler removal.
Prediction **[measured on a probe]**: about 5% on an effectful loop whose
round does one operation, less on parsers. Also pure recursion inside a
lambda, with no number. Sonnet, about an hour. Low priority on its own.
It mostly removes a misjudgement (copies made, then dropped) rather than
large cost.

**B. Monad laws for `%EffectBind` in `opt.rs`** (found here). `opt.rs`
has no rule for the effect natives: `%EffectBind` is an opaque `Prim`.
Two rewrites, valid because the IR is pure and `bind` is the tree's bind:

- *left identity*: `%EffectBind(Done(v), k)` becomes `apply k(v)`, which
  is a beta reduction when `k` is a literal;
- *associativity*: `%EffectBind(%EffectBind(c, λx. e), k)` becomes
  `%EffectBind(c, λx[…, k]. %EffectBind(e, k))`. When `e`'s leaves are
  `Done`, the first rule then removes the inner bind.

On the probe, `loopKnown` and `loopBump` differ only by this rewrite (the
dumps above): 8.36 G against 6.67 G, **20% fewer instructions**, about
845 per redundant bind **[measured]**. Day 18's IR has 41 left-nested
binds out of 491 (29 of 297 in its own code, 12 of 194 in `Std.Parse`;
`recursive` alone has three in a row: mark, then `left`, then `+ 1`). A
gain on expressions of 5 to 15% is a guess, **[estimated, low
confidence]**. Measure it on the benchmark before committing to a number.
B is independent of handler removal. Under a convention, stage 1 makes
it moot: T turns binds into matches, and the second `optimize` flattens
them by case of case. It keeps paying for effectful code that no
convention covers: IO, the roguelike's open-row handlers, General
clauses, and any residual fold. Its own risks: `Types` must learn the
`Comp` type (only `bool_` today). The new continuation captures `k`.
Check that nothing in the effect runtime relies on binds nesting left;
right-nesting is the usual fix for slow left-nested binds, so it is not
expected to. Sonnet or Opus (it generates IR that the effect runtime
runs), about 1 to 2 hours, measured on expressions and scan.

If either lane is run before stage 1, the stage 1 baseline (78.2 G) moves
and its prediction and stop number must be taken again from the new
figure.

## Probes

`docs/reviews/SW-7256-probes/`. Main's release binary, copied to scratch,
`STITCHWORT_JOBS=2 nice -n 15`, Speedwell, one or two runs each:

- `two.sw`: two `Parse.run` sites, `STITCHWORT_DUMP_IR='Two.main,Two.numbers'`.
- `spec.sw`: `loop` with a closure, against `loopBump`. Run each of
  `generic`, `special` and `empty` by renaming it to `main`
  (`sed "s/^def generic():/def main():/"`). `spec_known.sw` is
  `loopKnown`, the shape lane A would make. Instructions are from
  `/usr/bin/time -l run --native`:

  | | run 1 | run 2 |
  |---|---:|---:|
  | empty (start-up) | 0.759 G | n/a |
  | generic | 9.528 G | 9.529 G |
  | known | 9.115 G | 9.116 G |
  | special | 7.429 G | 7.341 G |

- `docs/reviews/SW-7247-probes/p.sw` (SW-7247's), dumped with
  `Probe.*,main` for `each` and `each[0]`.
- Day 18: `cd aoc && STITCHWORT_DUMP_IR='Aoc.Year2020.Day18.*' run
  Aoc.Year2020.Day18.main` on the first three lines of its input, and again
  with `'Std.Parse.*,Std.NonEmptyList.find*,Std.List.find*'`.

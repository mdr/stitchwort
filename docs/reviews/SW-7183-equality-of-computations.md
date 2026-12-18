# SW-7183: `=` between two computations read off a record field

Opus investigation, 18 Dec 2026, from SW-7178's finding. No compiler change.

## The problem

With `type Holder = { inner: Effect.Comp Effect.NoOp Effect.NoRes Nat }`,
`x.inner = y.inner` elaborates to
`let x1 := runPure x.inner; let x2 := runPure y.inner; x1 = x2`: an equation
between the results, not the computations. Written as `Holder.inner x =
Holder.inner y`, the same equation is `x.inner = y.inner`, between the
computations. Only the spelling differs.

## Is it intended? No: a gap in D1140 (a)

Two rules meet here (`crates/elab/src/effects.rs`):

- **Run in place at the empty row** (SW-367, D1055 (b);
  `docs/proposals/abilities.md`, "Effectful calls at the empty row"; `in_place`,
  around line 4495). In pure code, an expression that performs is elaborated in
  computation mode over the empty row, and each computation in it (an
  operand, an argument, a `let`'s value, a scrutinee) is run where it
  stands as `runPure c`. That is the general rule, and sound: nothing can be
  performed in the empty row.
- **D1140 (a)** (Matt, 24 Oct 2026; `docs/proposals/effect-polymorphism.md`,
  "D1140 (a)"): an operand of `=` whose own type is a `Comp` is *passed as
  written*, so `c = Done 3` with `c: Comp NoOp NoRes Nat` is an equation of
  computations. The test is `effects::passed_operand` (line 4069), and it
  reads the type "off the head": it only looks at an `Expr::Var` head with
  arguments (`comp_value`, line 4074). A dot form `x.inner` is an
  `Expr::Field`, so it is never passed, while `may_perform` does count it as
  performing (`compound_performs`, the `Field` arm, via `dot_performs`: the
  field's projection returns a `Comp`). So the field is run.

D1140 (a) says nothing about dot forms; the decision is clearly about the
operand's type, and the prefix spelling `Holder.inner x` is passed. So this
is an accident of the implementation, not a design choice.

## Probes (release binary, this branch; files in the lane's scratch folder)

| Written | Elaborates to |
|---|---|
| `x.inner = y.inner` (def, theorem hypothesis and conclusion alike) | `runPure` both, equation on `Nat` |
| `Holder.inner x = Holder.inner y`, `holderInner x = holderInner y` | `x.inner = y.inner` on `Comp` |
| `c = d` (variables), `a = b` (bound by `match`) | on `Comp` |
| `let a := x.inner; let b := y.inner; a = b` | runs both: `a`, `b` are `Nat` (the documented `let` rule) |
| `x.inner ≠ y.inner` | runs both (D1140 (a) left `!=` unchanged) |
| `x.inner == y.inner`, and `c == d` on variables | runs both, `decEq` on `Nat` (intended: `==` unchanged) |
| `x.inner = Effect.Comp.Done 3` | `E-TYPE-MISMATCH`: "this comparison is on `Nat`" |
| `x.inner = 3` | accepted, on `Nat` (with `c = 3` on a variable it would be `c = Done 3`) |
| `x.inner = y.inner ∧ …` in a `def … : Prop` body | `if (decEq …).holds then … else False = True` (in a `theorem` it is a plain `∧`) |
| `(c : Effect.Comp NoOp NoRes Nat)`, even as a whole `def` body, on a variable or a field | `E-TYPE-MISMATCH`: "expected `Comp …`, but this has type `Nat`" |

## Ways to state equality of the computations today

- Prefix field access, `Holder.inner x = Holder.inner y`, or a wrapper
  function: passed.
- Match the records and compare the bound variables.
- Annotation doesn't help: `(e : Comp …)` is refused for any `e` (last row),
  a separate bug.

## Recommendation: (b) unintended, fix under D1140 (a)

The end state: `passed_operand` reads the operand's type, not just its head,
so a field (`x.inner`, `x.a.b`), a dot call whose result is a `Comp`, and an
annotation with a `Comp` type are passed as `Holder.inner x` is. That only
completes D1140 (a), which Matt has already decided, so I don't think it needs
a new design note or D question: it is the orchestrator's call as a bug fix.
Its visible effects: `x.inner = 3` becomes `x.inner = Done 3`, `x.inner =
Done 3` checks, and SW-7178's `T.ext` exclusion for computation fields can go,
since `x.f = y.f` would then say what it says. Hashes of std or AoC statements
with such operands would move; a grep found no record type with a
computation field in std, `aoc/` or `games/`, so likely none do.

No guide paragraph: `Comp` is proof-only (`E-PROOF-ONLY`) and the guide
doesn't teach equations between computations; the rule lives in the
proposals. A hint isn't worth it once the fix is in.

Findings to file:
1. `passed_operand` misses dot forms (the fix above), with an example
   comparing `x.inner = Done 3` and `Holder.inner x = Done 3`.
2. `(e : Comp …)` is refused for every `e` (bug, separate).
3. A `∧` of equations in a `def … : Prop` body is elaborated through a `Bool`
   `if` when an operand is run; logically the same, but not the `∧` written
   (low).

# Induction

Part of the [proving guide](../proving-guide.md): recursion, induction along a function, an arm's equations and nested types.

- **Induction is recursion.** A theorem that calls itself on a smaller
  argument is a proof by induction; the recursive call is the induction
  hypothesis. For other measures, `decreasing e` (or `decreasing (m1, m2)`)
  after the type: each recursive call needs a proof that the measure went
  down, from `auto` (a guard `if next < n` in scope) or `[decreasing :=
  proof]`. `f.unfold x` is a `decreasing` definition's own equation, for
  `rewrite f.unfold x then …`; on unknown arguments `f x` doesn't unfold by
  itself.
- **`match induct (f args) with`: induction along a function.** When a
  proof about `f` recurses the way `f` does, start with `match induct` on
  the call instead of re-splitting `f`'s scrutinees by hand: `f`'s
  generated principle `f.induct` has one case per branch of `f`, and the
  goal is the one the call unfolds to. Each alternative is named for its
  case (`eq1`, `eq2`, and `eq2IfTrue`/`eq2IfFalse` where the arm's body is
  an `if`), and binds the case's variables, then its hypotheses (the
  guards and conditions), then its induction hypotheses, in order; `_`
  ignores one. All cases are required, in any order. Cases with one proof
  share an arm, `| eq2IfTrue p x xs h ih | eq2IfFalse p x xs h ih => …`,
  checked once per case like any or-pattern (every case binds the same
  names; `_` for one it lacks). The call may be by dot, `match induct
  xs.f a with`. Start from `match induct (f args) with ?`, which lists
  each case with its binders and goal. It works on std's
  functions too, with no `f.induct` named elsewhere in the file.
  `stitchwort doc f` lists `f.induct` and its cases. For
  `List.dropWhile xs p` (a `def` on `xs` with an `if p x` in its second
  arm):

  ```
  theorem dropWhileLength ∀ (p: Nat → Bool) (xs: List Nat):
      List.length (List.dropWhile xs p) ≤ List.length xs :=
    match induct (List.dropWhile xs p) with
      | eq1 _ => arithmetic
      | eq2IfTrue p x xs h ih => arithmetic
      | eq2IfFalse p x xs h => arithmetic
  ```

  The first case binds `p`, the second `p x xs`, the condition `h`, and
  the induction hypothesis `ih`. A body that starts with `let next <- e`
  on an `Option` or `Result` splits there too: cases `eqContinues…` (with
  `next` and `isSome: e = Some next`, the rest's splits below) and
  `eqStops` (`isNone: e = None`; on `Result`, `err` and `isErr: e = Err
  err`), `examples/accept/function-induct-bind.sw`. Reach for it whenever you would write a
  `match` on `f`'s scrutinees plus a guard or step lemma to say what `f`
  does in each case (`examples/accept/match-induct-std.sw`,
  `examples/accept/match-induct.sw`). A recursive call inside a `match`
  that isn't `f`'s last step (`c && (match step owed x with | Some still
  => f still rest | …)`) gets an `ih` under that alternative, with its
  equation as a premise: `ih: (still: Nat) → step owed x = Some still →
  …`; in the proof, `match hs: step owed x with` and pass `ih still
  byComputing` (the alternative refines the premise to `Some still = Some
  still`), `examples/accept/function-induct-nontail-match.sw`. An arm below a
  guarded arm whose patterns take only some of its values (G1, D3697)
  keeps one case, whose hypothesis is the one its equation takes: wherever
  the guarded arm's patterns match, its condition is false. For
  `| [comma, closer, ..after] if isComma comma && … => … | [leaf, ..after]
  => …`, case `eq3` binds `notArm2: ∀ (closer: Kind) (after1: List Kind)
  => after = [closer, ..after1] → (isComma leaf && …) = False`: a guard
  written as a `Bool` is stated `c = True` in its own case and `c = False`
  below, `&&` unsplit (`guard.read` gives the `∧`), and one written as a
  proposition (`if x = y`, `if n ≠ 3`, `if h: P`) as `P` and `¬P` (D3699;
  `if h: b = True` fails as `b = False`; a `&&` guard whose proof the arm
  uses, `if i < n && 0 < i => xs.getLt i`, is a `Bool` too, `(i < n && 0 <
  i) = True`, its `.read` the `∧`).
  A proof that doesn't need it ignores it, or passes it whole to a lemma
  stated the way `f.eq3` states it; one that needs the next value splits
  `after` and applies it, the equation by `byComputing`, which gives the
  `= False` fact to `rewrite` with:

  ```
  | eq3 b leaf after notArm2 ih =>
    match after with
      | [] => byComputing
      | [closer, ..after1] => rewrite notArm2 closer after1 byComputing then ih
  ```

  Several guarded arms above one arm give it one such hypothesis each,
  never more cases (`examples/accept/match-induct-guarded-overlap.sw`,
  `match-induct-guarded-overlap-several.sw`). The same holds for a guarded
  alternative of a `match` on an expression (`match f rest with | [y,
  ..more] if x == y => … | kept => …`): the catch-all's case binds
  `notAlt1: ∀ (y: Nat) (more: List Nat) => f rest = [y, ..more] → (x ==
  y) = False`; to use it, `match hs: f rest with` and pass `notAlt1 y
  more byComputing` (`examples/accept/function-induct-guarded-catchall.sw`,
  `match-induct-guarded-alternative.sw`). A guard written as a
  proposition there gives no `f.induct` yet.
- **Arms have equations.** Every `def` with arms gets `f.eq1`, `f.eq2`, …
  (one for each arm, in the order written): the call on that arm's patterns
  equals its body. An arm an earlier arm overlaps takes a hypothesis for
  each overlap (`notArm1: x ≠ 3`). `stitchwort doc f` lists them, with `[stuck]` on the ones
  to use and the reason for any it couldn't make. Prefer one to `f.unfold`
  plus a hand-written `match`, or to a helper lemma that restates a step.
  They help where `f`'s call is stuck: on a variable (`rewrite f.eq3 x h1 h2
  in …`, the hypotheses proved by `arithmetic` or `byComputing`), and in `decreasing` and
  `opaque` definitions. A call with constructors already computes, so
  `rewrite f.eq2 then …` there is `E-REWRITE-NOTHING`: let `byComputing` or `cases`
  compute it. Adding an arm renumbers the ones after it, and a name that no
  longer exists is `E-UNKNOWN-NAME` pointing at `doc`.
- **Nested types**: for `type Packet = | Number (value: Nat) | Packets (items: List Packet)`,
  the compiler generates `Packet.size`, `Packet.induct` (the `Packets` case
  gets `List.All motive items`) and `Packet.inductMem` (every member `q`
  with `List.Mem q items`). `decreasing Packet.size p` with `items.attach`
  makes recursion through the list need no proof
  (`examples/accept/nested-data-induction.sw`).

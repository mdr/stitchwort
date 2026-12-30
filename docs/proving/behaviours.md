# Behaviours lanes rediscover

Part of the [proving guide](../proving-guide.md).

Each of these cost a lane time more than once (SW-4198; all checked on a
scratch file on 19 Nov 2026).

- **A `match` with a proof in an arm takes every variable in scope**
  (SW-7794). A proof written in a computing definition's body, most often
  one `auto` finds (`Http.Wire.no 400 "…"`'s `200 ≤ code ∧ code ≤ 599`,
  an index's bound), becomes a theorem of its own that takes every
  variable in scope, used or not, so that rewriting the proof doesn't
  change the definition's hash (docs/proposals/importer-needs.md §3.2).
  The `match` whose arm holds it has to pass them, so it takes them too.
  Two calls of that `match` that differ only in a variable its arms never
  use then don't compute equal while its test is unknown, and the error
  shows two sides that print the same (`(match xs.get (b - b) with …)` and
  `(match xs.get (b - b) with …)` aren't equal), with a note that names the
  variable, "`searched` is `a` in one and `b` in the other" (SW-7837). Split
  the test first; each arm then computes:

  ```
  def code (n: Nat) [auto final: 200 ≤ n]: Nat := n

  def look (searched: Nat) (xs: List Nat): Nat :=
    match xs.get (searched - searched) with
      | None => code 400
      | Some blank => blank

  theorem lookSame (xs: List Nat) (a b: Nat) (h: a - a = b - b): look a xs = look b xs :=
    rewrite h then
      match found: xs.get (b - b) with
        | None => byComputing
        | Some blank => byComputing
  ```

  `rewrite h` alone proves it when the arm is `400` and not `code 400`. It
  is rare: 11 of std's 2,784 lifted matches, 8 of them in `Http/Wire.sw`
  (23 Dec 2026).

- **A lemma's proof is sealed** (D3722). No declaration sees how a theorem
  was proved, only its statement: `byComputing`, `rewrite` and unification
  never compute through a lemma's proof, and `unfolding` can't name a
  theorem (`E-UNFOLDING-THEOREM`). It rarely matters: any two proofs of
  one statement are equal (rule I, docs/core.md "Proof irrelevance"), so
  two terms that differ only in which proof they hold are equal by
  `byComputing`, and a cast into data computes when its ends agree (rule
  K). What stays stuck is a `J` or match into data along a hypothesis
  whose sides differ: rewrite with it instead.

- **An unknown inside a proof isn't inferred.** Since proofs are never
  looked at, an argument that appears only inside a proof can't be worked
  out from it: in `pick ?n p = pick 3 q`, for a `pick` that returns a
  proof, `?n` stays unknown (`E-CANNOT-INFER`). Write the argument out, as
  `Std.Set.Spec`'s lemmas pass their function to `Map.getAlter`
  (D3725).

- **`&&` and `++` group to the right.** `a && b && c` is `a && (b && c)` and
  `xs ++ ys ++ zs` is `xs ++ (ys ++ zs)`: `byComputing` proves both as they
  stand. `Bool.andAssoc` and `List.appendAssoc` have the *left*-nested form
  on their left side, so a bare chain has nothing for `rewrite` to find
  (`E-REWRITE-NOTHING`, "found no `(a && b) && c`"; the note says the goal
  already holds). They fire where the goal spells the brackets, and
  `rewrite <-` goes the other way, as in
  `rewrite <- Bool.andAssoc a b c at h` on `h: (a && (b && c)) = True`.
  Bracket a `Bool` side of an `=` (`((a && b) && c) = …`): `&&` binds looser
  than `=`, so `(a && b) && (c && d) = e` reads as `(a && b) && ((c && d) =
  e)`. How a chain's parts are taken apart is in
  [statements.md](statements.md) (`Bool.andRight`).

  ```
  theorem regroup (xs ys zs ws: List Nat):
      (xs ++ ys) ++ (zs ++ ws) = xs ++ (ys ++ (zs ++ ws)) :=
    rewrite List.appendAssoc xs ys (zs ++ ws)
  ```
- **`!=` is a proposition.** In a statement or hypothesis `a != b` is `¬ (a
  = b)`, so `(h: a != b)` is fine (and the same as `a ≠ b`), but `(a != b) =
  True` is `E-NOT-A-TYPE` ("in a statement, `!=` is the proposition, not a
  `Bool`"; the note says to ascribe `((a != b): Bool)` for the test). To say
  a *test* is false, write `(a == b) = False`, and turn it into `a ≠ b` with
  `DecEq.soundFalse a b h` (`import Std (DecEq)`; [decisions.md](decisions.md), "A decision is a
  record"). `a ≠ b` doesn't give `(a == b) = False` by `byComputing`: the
  equality test is stuck on `a` and `b`.
- **`if x == y` and `if x = y` are different terms** (SW-5881; probed in
  `docs/proposals/non-linear-patterns.md`). `x == y` is a `Bool` test,
  `(x.decEq y).holds`; `x = y` is the proposition's decision. `auto` and a
  `decreasing` call read the fact of either (`if n == 0 then … else f (n -
  1)` checks as `if n = 0` does). What differs is what a proof then holds:
  `if h: x = y` names `h: x = y` in the `then` branch and `¬(x = y)` in the
  `else`, so `rewrite h` works at once, while a `==` test gives the proof
  `(x == y) = True` or `= False` (as a guard's fact, in [induction.md](induction.md)), to turn into `x
  = y` or `x ≠ y` with `DecEq.sound` or `DecEq.soundFalse`. So where a
  definition's proofs will rewrite with the equation, write `=`; `==` stays
  right for a plain test and for `Bool`-valued code (`&&`, `filter`
  predicates). Changing one to the other changes the definition's hash and
  the shape its proofs see, which is why there is no lint: whether a proof
  will want the equation is the author's call.
- **Importing.** Import a name from its namespace: `import Std.List (map)`
  (`import Std.List (map as listMap)` renames).
  There is no way to write the method's qualified name as the item:
  `import Std (List.map)` is `E-PARSE` ("expected a name to import") and so
  is `import List.map` ("expected a namespace"). Where you only need a call,
  `xs.map f` needs no import, and `List.map xs f` needs `import Std (List)`. Two `(..)` imports that both bring a name make each *use* of it
  `E-AMBIGUOUS` (`import Std.List (..)` and `import Std.Option (..)`, then
  `map`: "`map` could mean `List.map` or `Option.map`"); the note's fix is
  to import the one you want by name, which wins over any `(..)`. Parameter
  order is the data first: `map xs f`.
- **`rewrite` takes an equation, not a definition's name.** `rewrite double
  then …` with `def double (n: Nat): Nat` is `E-REWRITE-RULE` ("this has
  type `Nat → Nat`, which isn't an equation"). To unfold: `byComputing`
  when the call's arguments let it compute (a plain `double n` does, `n + n`
  being its body); `f.unfold x` for a `decreasing` definition (`rewrite
  half.unfold n then …`; the goal then shows the body, `if n < 2 then 0 else
  half (n - 2) + 1`, or `(step of f) …` where that starts with a `match`); an
  arm's equation `f.eq2` where the call is stuck on a variable ([induction.md](induction.md), "Arms
  have equations").
- **A `match` refines the hypotheses too.** After `match c: isBig n with`,
  a hypothesis `found: pick n = Some m` has `isBig n` replaced in each arm,
  so `rewrite c at found` there is `E-REWRITE-NOTHING` and the error says
  the `match` replaced it. Use `found` as it is. (The example's `True` arm
  gets `W-UNREACHABLE`, since `found` is already `None = Some m` there; that
  is a warning, not a failure.) [errors.md](errors.md), `E-REWRITE-NOTHING`, has the example file.
  The same goes for a generated equation (`rewrite classify.eq.none xs r at
  found`) whose left side computes to a term with the scrutinee in it: the
  error says `found` was already refined by the `match`
  (`examples/reject/rewrite-equation-refined-by-match.sw`, SW-6257).

  ```
  theorem asIs (n: Nat) (m: Nat) (found: pick n = Some m): n = m :=
    match c: isBig n with
      | True => Void.impossible (Option.noneNotSome m found)
      | False => Option.someInjective found   -- not `(rewrite c at found)`
  ```
- **A fact in a record's field is refined only once the field has a
  name.** A hypothesis `held: Holds x` shows the record's parameters, not
  what its field `none: half x = None` states, so `match h: half x with`
  finds nothing (`W-MATCH-NOT-FOUND`, whose note names the field). Bind it
  first: `let none := held.none`, then the `match`
  (`examples/accept/match-found-record-field-let.sw`).
- **A guard in a proof's `match` refines the goal, as `match` on its
  condition does** (D3701). In a theorem, `| c if c == '(' => …` replaces
  `c == '('` by `True` in the arm and by `False` in the arms below, in the
  goal and in the hypotheses, so a goal stuck on the program's `if c ==
  '(' …` computes and a proof can follow a guarded program arm for arm.
  A hypothesis whose type mentions the condition is refined too, under
  the name the arm gives it; where that fails and the condition is a
  `Bool` variable (`| 0 if flag => …`), it is split where it is, as
  `match flag` would, so `flag` itself is `True` in the arm and `False`
  below.
  The arm gets the fact `(c == '(') = True` and the arms below `(c == '(')
  = False` (a decided proposition `P` gives `P` and `¬P`); `cases` and
  `arithmetic` use them, and the goal lists an unnamed guard's fact as a
  line under the context, in the arm's names (`c == '('`, a `Bool` fact that is `True` printed bare, then `(c == '(') = False` below; a named
  guard, `| c if g: c == '(' => …`, shows as `g`, in the arms below as the
  fact), as it lists a catch-all's (`examples/goals/guard-facts.sw`). A `rewrite g` or `rewrite f.eqK … g` there
  finds nothing to rewrite: drop it (`L-REWRITE-UNNEEDED`, for a
  rewrite of the goal or `rewrite … at h`; the proof must check without
  it, else the error stands and the guard splits as before). Where the goal
  can't be generalised, or an arm fails refined but checks unrefined, the
  guard gives the fact without refining;
  `match g: c == '(' with | True => … | False => …` then tells you why
  (`E-MATCH-MOTIVE`).
- **A `?` prints its goal only when the checker reaches it, and only `?`
  does.** There are no named holes in a proof: `?hole` is `?` applied to a
  name `hole` (`E-UNKNOWN-NAME` for it, and a goal `(x: _) → _`). A bare `?`
  prints `[GOAL]` with the names in scope and the goal, in a theorem's
  body, a `match` arm (even with an error in a sibling arm), a `rewrite … then
  ?`, an argument (`Nat.leTrans a b c h1 ?`) or after `cases then`. It
  prints no goal when an error comes earlier on the path to it (`let x :=
  oops` then `?`, or `rewrite zzz then ?` with an unknown rule), when its
  declaration doesn't parse (a bad `calc` line), or when it has no
  type to be checked against (`let x := ?` says "the type here isn't known
  yet"). To see a goal reliably, use `stitchwort goal --at FILE:LINE[:COL]`
  (docs/syntax.md, "The goal at a point"): it needs no `?` and still answers
  past an earlier error, and on a `rewrite` rule or a `calc` line it gives
  the goal before and after (`before ⊢ …`, `after ⊢ …`). Without a project,
  pass the file: `stitchwort goal --at scratch.sw:4:19`.
- **A proof block goes by indentation, not braces.** A sequence of `let`s
  and a closing term is written on indented lines, with no `{ … }`. A
  brace after `:=` is a record literal or update: `:= {` then `byComputing`
  is `E-NOT-A-RECORD` ("this record literal needs a record", the goal type
  `a = a` isn't one), and with a `let` inside it is `E-PARSE` ("expected
  `|` and the fields to update, but found `}`"), which points at the closing
  brace, far from the cause. Delete the braces and indent the lines.

  ```
  theorem block (a b: Nat): a + b = a + b :=
    let same := a + b
    byComputing
  ```

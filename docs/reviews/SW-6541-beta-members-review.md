# SW-6541 review: beta-reducing piped lambdas before a group's kernel check

Branch `lane/SW-6541`, commits c143dbeb8, 30e4be8df, 0c5687481. Reviewed by reading
the diff and the code it touches; nothing built or run.

## What the change does (verified)

`crates/elab/src/kernel.rs:207`: `define_group` now calls
`beta_members::reduce` before `saturate`. `reduce`
(`crates/elab/src/beta_members.rs:27-41`) rewrites, bottom-up (`Term::rewrite_up`,
`crates/core/src/term.rs:869`), every `App(f, Var ix, _)` whose `f` is a `Lam`
(optionally under `Ann`, through `Loc`s) and whose lambda body mentions a `Def` of
the group (`beta_members.rs:46-63`), to `body.instantiate_var(ix)`. Bodies only, not
types. The kernel (`crates/core`) is untouched. The summary is accurate.

## 1. Soundness

**The rewrite cannot make the kernel accept a non-terminating group, because the
kernel checks the reduct itself, and the reduct is a term the user could have
written.** `(y => body) x` with `x` a variable reduces to `body[x/y]`; replacing a
variable by a variable stays inside the fragment the elaborator already produces
(e.g. `(y => match y with …) x` becomes `match x with …`, a `Case` on `Var`, which
is what a written `match x with` gives). So any false acceptance would be a bug the
kernel already has on hand-written source, not one this lane introduces. Points
checked:

- **Substitution / de Bruijn.** `instantiate_var` (`term.rs:637-643`) maps, at depth
  `d` inside the body: `ix < d` unchanged, `ix == d` (the lambda's variable) to
  `to + d`, `ix > d` to `ix - 1`. `to` is the argument's index in the redex's own
  context, which is the lambda's context minus one binder, so this is exact wherever
  the redex sits; `rewrite_up` passes terms in their local context, and indices are
  relative, so enclosing binders need no extra shift. `map_vars_with`
  (`term.rs:740-800`) also remaps `Case`/`NumCase` scrutinee indices and adds
  `names.len()` for branch binders, so a `match y` becomes a `match x` correctly.
  No capture is possible with de Bruijn indices. Correct.
- **Which `x`.** Any `Var`: a parameter, a matched field, a let-bound variable, a
  lambda's variable, a recursive-function field. In every case the reduct is
  beta-equal to the original and the termination checker then sees `x` with the
  `Info` `x` already has (`termination.rs:779-800`, `relate`). There is no `y` left,
  so the question "is y really x" never reaches the checker; it sees only facts about
  `x` that it derived itself.
- **Let-bound `x`.** `termination.rs:608-627`: a `let` variable gets exactly the
  relation of its value (`relate`), with `alias: None, parent: None`. A `match` on it
  (now possible through the reduct) gives its fields `smaller_than` that relation
  (`termination.rs:628-660`). A value rebuilt from the enclosing match (`Le`) or a
  one-field wrap of a strict part (`Lt`) is sound for this; anything else (e.g.
  `Node 0 [tree]`) relates to nothing. Same rule as a written `let v := …; match v
  with`, which the kernel already accepts as input. No new exposure.
- **Lambda parameter as `x`.** `(z => (y => f y) z)` reduces the inner redex to
  `f z`; `z` is unknown either way (`termination.rs:587`).
- **`Ann`.** `pipe.rs:132` builds `Ann(lam, Π…)`; the reduction drops the
  annotation. The reduct is type-checked against the definition's type by the
  kernel, so at worst a term the original would refuse is accepted with its real
  type; never an unsound one.
- **Implicit vs explicit.** `reducible` ignores both icits. A mismatched redex is
  ill-typed and the elaborator never builds one; the reduct is checked anyway.
- **Several arguments, nesting.** `(y z => b) x w`: bottom-up, the inner
  `App(Lam y. Lam z. b, x)` reduces first, then the outer `App(Lam z. b', w)` if `w`
  is a variable. If `x` isn't a variable nothing reduces. A reduct can't create a new
  redex with a lambda head, since the substituted thing is a variable. Correct.
- **Types/statements.** Not rewritten (only `members`' bodies; types come from
  `ev.def(id).ty()`). Theorems' bodies go through `define_group` too, which is
  harmless for the same reason.
- **`decreasing` definitions.** `decreasing.rs` calls `define_group` at ten sites, so
  generated measure/fuel bodies also pass through `reduce`. Same argument applies;
  the unchanged prelude hash snapshot suggests none of them contain such a redex.

Verdict on 1: no soundness hole. The real risk this kind of pass carries is a
*wrong* substitution silently checking a different function than the source; the
code is right, but no test pins the shift under extra binders (see 4).

## 2. Is anything trusted?

No. `k::define_group` (`kernel.rs:213`) receives the reduced members and does its
full type and termination check on them; they are what is stored and hashed (hence
the moved `viaLambda*` hashes). `dump_kernel_declaration` and the error path
(`unfinished_dependency`, `saturate::explain`) use the reduced terms too. The
elaborator's own copy, if used for running, is beta-equal, so it agrees.

## 3. Hash churn

Only bodies with a lambda applied to a variable *whose body mentions a group
member* change. For a clause lambda the lambda body is `f.%matchN y`, so it fires
only when the lifted match is itself in the group, i.e. its arms call back into the
cycle. Such definitions mostly failed termination before, so few existed. Grep
estimate (piped clause lambdas or `|> (v => …)`): aoc 19, std 15, tools/fmt 23,
rogue 0. Nearly all pipe a non-variable (`value.toList`, `Key.next …`,
`Ord.compare a b`) or sit in a non-recursive definition (`Header.within2..6a`,
`textSpells1`, `infixText`, `Parse/Tokens.sw:151`). I found none that is both
recursive with a piped variable and calls back into its group. tools/fmt's
`@allow "matches"` definitions keep their plain `match` (the lane only reworded the
comments), so they don't move. Expected churn outside `match-if-and.sw`: none, or a
handful. The verifier's hash snapshots and Overmind's checks will confirm.

Minor: `rewrite_up` recurses (nesting budget "elaborator") where `subterms` uses a
work list. A very deep body (an 850-deep constructor chain) that also contains a
qualifying redex could now hit the nesting budget. Only bodies with a redex are
rewritten, so this is unlikely. File it as a note; not blocking.

## 4. Soundness examples

`examples/soundness/clause-lambda-rebuilt.sw` covers the main risk (rebuilt value
still no smaller) and its snapshot shows the right error. Two gaps:

**(a) Shift under binders (must-fix, small).** A wrong index would point `t` at a
matched part and accept a loop. Neither example pipes from under a `case` binder:

```
-- expect-error: E-TERMINATION
type Bin = | Tip | Fork Bin Bin

def spin (b: Bin): Bool := match b with
  | Tip => True
  | Fork l r => b |> (t => spin t)
```

`b` is index 2 inside the arm (`r`=0, `l`=1); a wrong shift gives `spin l` or
`spin r`, which would pass. Ideally a second definition in the same file checks the
lowering of outer variables too: `| Fork l r => l |> (t => spin b)` (lambda variable
unused, outer `b` lowered by one).

**(b) Let-bound bigger value (nice to have).**

```
-- expect-error: E-TERMINATION
type Tree = | Leaf | Node (label: Nat) (kids: List Tree)

def treesOk: List Tree → Bool
  | [] => True
  | [tree, ..rest] => treeOk tree && treesOk rest

def treeOk (tree: Tree): Bool :=
  let big := Node 0 [tree]
  big |> matches | Node _ kids => treesOk kids
```

`kids` is `[tree]`, so this loops; `big` must relate to nothing. It exercises the
new route into the kernel's let rule.

An accept neighbour for (a), `| Fork l r => b |> (t => match t with | Tip => True
| Fork l2 _ => spin l2)`, would show that the shift is right in the positive
direction as well.

## 5. Docs

- `docs/core.md`: no change needed; the kernel's rules are unchanged. The
  elaborator's pre-kernel passes (`saturate`, now `beta_members`) aren't documented
  there and don't belong there.
- `docs/syntax.md` bullet: accurate (fires only when the lambda calls a cycle
  member; any variable; annotated lambdas included; a lambda passed as an argument
  isn't touched). One wording fix: "the checker is given the body with `tree` in
  place of `y`" undersells it. The *definition itself* becomes the reduced body: its
  hash, its equation lemmas, and what `unfold` shows all change. Suggest "the
  definition is given to the kernel with …".
- `docs/guide/07-recursion.md`: "fed a parameter" is narrower than the rule (any
  variable, such as a matched part). Fine for a guide.

## Verdict

**Merge with fixes.**

Must-fix:
1. Add the shift-under-binders soundness example (4a), with its snapshot.

Should-fix (cheap):
2. Add the let-bound example (4b).
3. In `docs/syntax.md`, change the wording: the definition, not just the checker's
   view, is the reduced body.

Not blocking: the `rewrite_up` recursion depth (3), which is a note at most.

# The general tactics

Part of the [proving guide](../proving-guide.md), whose table says which tool fits which goal.

Import what you use: std's theorems live in namespaces that need an import
(`import Std (Nat)` for `Nat.modLt`; without it, `E-UNKNOWN-NAME` says so).

- **`byComputing`** proves `a = b` only when both sides compute to the same value,
  and a goal that computes to `Unit` (an arm of a `Prop`-valued definition).
  Two closed `Bag`s, `Set`s or `Map`s, or values of another abstract type, that
  were built differently are equal if their type's `==` says so
  (`[1, 2].toBag = [2, 1].toBag`).
  `+` computes when either side is a number or a `Succ`: `1 + c` and `c + 1`
  both compute to `Succ c`, and `m + n` with both unknown stays. A goal stuck on a variable
  needs a `match`, `cases` or a lemma.
- **`cases`** proves what holds because every case works out. At each case
  it does three things, in order (docs/proposals/cases-closing.md §4):
  1. **Opens the facts**, with no branching. Every hypothesis is a fact,
     named or not. A conjunction, a record of proofs or a test fact
     (`(a && b) = True`) gives its parts; `∃ x => P x` gives a witness `x✝`
     (a name you can't write) and `P x✝`; `Some x = Some y` gives `x = y`,
     and an equation with a variable side replaces the variable (`f x = f y`
     needs no `rewrite`).
  2. **Splits**, only where nothing closes the case: an `A ∨ B` fact; what the goal is
     stuck on (a variable or call of a type with two or more constructors,
     innermost first); what a fact waits for (`connects: Connects shape d`
     splits `shape`, `d.opposite = d` splits `d`); then a recursive
     value once (the last resort) and a goal variable (the fallback).
  3. **Closes**, before each split: computation; a contradiction (two
     constructors, `e = True` beside `e = False`, or a fact with no
     variables that its decision procedure says is false); a fact of the
     goal's type; `then t`; the pair of proofs for a conjunction; `x = Some v`
     beside a fact it makes false, such as `x.isNone = True`; `arithmetic`;
     the goal's own decision procedure; an implication applied once to a
     fact that is its premise. A goal `A ↔ B` is its two directions, each
     `cases` under its hypothesis; `A ∨ B` takes the first side a closer
     proves; a `Π` goal has its binders introduced.

  What it never does, and what to write instead: use a lemma it wasn't
  given (`cases then byFacts [lemma]`); choose a witness for an `∃` goal
  (`(w, cases)`); unfold what doesn't compute, an opaque definition or one
  stuck on a list (`rewrite f.unfold at h then cases`); do induction, or
  split a recursive value twice (recursion, `match induct`); chain
  implications or apply a `∀` fact (`byFacts`); rewrite with an equation with
  no variable side (`rewrite h then cases`). It puts one known value into
  one fact, so `f x = Red`, `x = None` and `f None = Blue` stay open together
  (`rewrite` the second at the first).

  `cases x, y then t` splits only what it names, in turn (`cases shape,
  connects`: `connects` is an `∨` once `shape` is split), then `t` and the
  closers; it is the way past `E-CASES-BUDGET` when plain `cases` splits
  what the proof doesn't need. At most **64 cases** (256 on the second
  try) or 20 million evaluation steps. A failure shows the path in your
  words, the hypotheses, and a note for each fact it couldn't use and why.
  In `cases then …`, a constructor's fields are hygienic (`record✝`):
  `match` first to name them. Examples: `examples/accept/cases-*.sw`.
- **`arithmetic`** proves `<=`, `<`, `=` on `Nat` and `Int` (and contradictions)
  from every arithmetic fact in scope: parameters, pattern variables, a
  plain `if`'s condition and a `match`'s equation in a `decreasing`
  definition (neither needs a name), and `let`s; and, when those aren't
  enough, from the proof fields of the records in scope (`weight.ok` of a
  `weight: Weight`, `n.fits` of a `SafeNat`), so don't write `let ok :=
  weight.ok` or `arithmetic [weight.ok]` for it. `<`, `≤`, `=` and `≠`
  between two `Date`s, `Instant`s, `Duration`s or values of any type with
  one field, a number, are read as the same between the numbers, so don't
  turn them into numbers by hand with `Date.lessIsDays`. Pass other facts as
  `arithmetic [lemma a b]`. It knows `-`, `max`, `min`, multiplication by a literal, and `x / k`
  by a literal only by its two bounds (`(x / k) * k ≤ x ≤ (x / k) * k + k -
  1`), with `x % k` as what is left; so it proves that a multiple of the
  divisor doesn't matter to a remainder, `(y + 400) % 4 = y % 4` and
  `(y + j * 4) % 4 = y % 4`, and moves the quotient, `(y + 400) / 4 = y / 4
  + 100`, on `Nat` and `Int`. `x * y`, `List.length xs` and calls are atoms
  it knows nothing about. In a `match`'s catch-all arm it knows the value is
  none of the numbers above (`| 10 => … | _ => arithmetic` has `month ≠ 10`).
  A fact `¬(p ∧ q)` of two comparisons is `¬p ∨ ¬q`, at the price of a second
  check of the definition (SW-8752).
  It reads a hypothesis `x ∈ a ..< b` (or `..=`) as `a ≤ x` and
  `x < b`, and proves such a goal from the bounds. A membership in a list
  written out is one case per element, each with the element on the left:
  `q ∈ [x]` unfolds to `x = q`, not `q = x`. Its failure
  message's model "may not be a real counterexample". Division is total
  (`x / 0 = 0`, `x % 0 = x`, as in Lean), so `Nat.divModEq` and most
  remainder lemmas (`Nat.modMod`, `Nat.modAddMul`, `Nat.mulModMod`) hold for
  every divisor and take no hypothesis; the few that are false at 0
  (`Nat.modLess`, `Nat.modLt`, `Nat.divAddMul`, `Int.modNatLt`) ask for
  `d ≠ 0`.

- **`rewrite repeatedly [rules]`** (docs/syntax.md, "`rewrite repeatedly`")
  is for a goal that needs the same few lemmas in several places, in an
  order you would otherwise work out by hand: `List.appendAssoc` and
  `List.filterAppend` across a list of pieces, or a printer lemma and the
  recursive call in each arm. Reach for `byComputing` first (what computes
  needs no rule), then one `rewrite` where one step does it, then
  `rewrite repeatedly`. List lemmas with their arguments left open, unless
  `match` or `cases` has computed the goal past the lemma's left side as
  written: then give the arguments (`wordsSnoc comment [" ", ..out]`), or the
  search compares by computing, which is slow for large terms and may not
  find it. A rule that fits its own result (`Nat.addComm`) is refused; use
  `algebra`. What is left closes by computing, a hypothesis or a part of
  one, or as a conjunction of parts that each close so: `True = True ∧ ("("
  == "(" && True) = True` needs no `then cases`. After `then`, state what is left (`then (t: P)`) or close with
  `arithmetic` or `cases` (W-REWRITE-REPEATEDLY-UNSTATED).
- **`rewrite p then t`** replaces `p`'s left side by its right side in the
  goal and checks `t` against the result; `rewrite <- p`, `rewrite p at h`.
  It needs a known goal (`E-REWRITE-NO-GOAL` otherwise). It replaces every
  occurrence of the first instance it matches. It looks for the left side
  in the goal *as written* first (the form goals are printed in, calls kept,
  so `rewrite isSafeCorrect _` finds `isSafe { levels = xs }` and the next
  goal keeps `isSafe`), and uses that when no copy of the left side is
  left hidden inside a call. When the left side is only inside a call, it
  next unfolds just the calls on the path to it and keeps the rest folded
  (`Parse.Follows` around a parser stays `Parse.Follows`, and only that
  parser is opened), under the same check. Otherwise it looks in the
  goal *as it computes*, so a rule can still rewrite inside a definition.
  When both find nothing, a call the goal shows that steps at once (an
  argument is known: `(printer.write " ").words`) is still found, with the
  rule's open arguments solved from the call's. Arithmetic the goal already
  unfolded is not there to find (8 items in agentic-proving.md §5 E). Give
  the rule its arguments when you can ([performance.md](performance.md)). Inside a function argument it
  goes through the call's congruence lemma (`List.mapCong`, …). A rule for
  `/` also rewrites the `/` inside `x % 2`, since `%` computes to
  `x - x / 2 * 2`: rewrite the `%` rule first (SW-976 item 4, AoC 2021
  day 16 notes).
- **`match e:` and `cases`** look for `e` the same way: in the goal and
  the hypotheses *as written* first, comparing up to computation, so
  `xs.map (f a)` finds the goal's `xs.map (y => f a y)` and the arms keep
  the goal's calls (`double a`, not `a + a`). When `e` is only inside a
  call, they next unfold just the calls on the path to it, so the arms keep
  the rest of the goal folded (`examples/accept/match-partial-unfold.sw`).
  They keep either only when it
  replaces everything the search *as it computes* would; otherwise (a copy
  of `e` inside a definition the goal mentions, or an `e` that computes
  to a constructor) they replace what that search finds, and the arms'
  goals hold no calls (`examples/accept/match-as-written.sw`).
- **`calc`** chains steps `_ = e := proof`, `_ <= e`, `_ < e`, or `_ ↔ q`
  between propositions; a step with no proof is `byComputing`. Use it when `rewrite` picks the wrong occurrence, or
  to say exactly which form you want.

- **Hypotheses are ordinary values.** Pass them on, take them apart with
  a tuple pattern (`let (x, a, b) := h`), `match`, `.left`, `.right`;
  `Void.impossible` from a contradiction.

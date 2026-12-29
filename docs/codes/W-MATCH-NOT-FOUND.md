# W-MATCH-NOT-FOUND: A named `match` that didn't find its expression in the goal

A `match h: e` generalises the goal and hypotheses that hold `e`, but it found no occurrence of `e` there. It looks in the goal as written first, where a call of `e`'s own function is an occurrence if it is equal to `e` up to computation, and then in what the goal computes to, where only the same term is one: `match c: xs.find isBig` doesn't find the `xs.find isLarge` inside a definition that the goal mentions, even if the two functions have the same arms. (`rewrite` does: it compares up to computation there too, so `rewrite` with a fact about `xs.find isBig` replaces it.) Every arm then has the goal unchanged. Write the expression as the goal shows it, `rewrite` the goal into that form first, or bind the expression with a `let` before the `match`.

A `match` in an arm of one that isn't in the goal has the goal as it was too, so it may be right and still not be found. Where the error says at the outer `match` that it decides nothing, only that one is named: mend it first.

A `match` over a proof (`e`'s type is a proposition) isn't warned about: splitting the proof is what the `match` is for, and a proof is never expected in the goal.

A record hypothesis shows only the record's parameters: with `type Holds (x: Nat) = { none: half x = None }`, a hypothesis `held: Holds x` has `half x` in no type the search reads, though `held.none` is about it. When the expression is in the type of a field of a hypothesis in scope, or of a premise of the goal still to be introduced, a note names the field and says to bind it first: `let none := held.none` before the `match` (after `held =>` for a premise), which then finds the expression in `none` and refines it (`examples/accept/match-not-found-record-field.sw`, and `match-found-record-field-let.sw` beside it). A record that is itself a proposition has no fields to take out, and gets no note.

A `match` on several expressions looks for all of them before deciding any. If the program tests the second only after the first came out one way, the second is inside an arm of the first decision and appears in a hypothesis only once the first is decided, so it isn't found. When another of the `match`'s expressions was found, a note says to nest the two: `match` on the first alone, and on the second inside its arm; or to leave the splitting to `cases`, which takes the decisions in the program's order. If the same `match` is also told a case is missing (`E-NONEXHAUSTIVE`), that error marks the expression not found and offers no arm to add: with the hypotheses unrefined, a case they rule out isn't dropped, so the case may be impossible.

```sw broken
import Std (Nat)

def double (n: Nat): Nat := n + n

theorem notFound ∀ (n: Nat): double n = n + n := match h: n * 2 with
  | Zero => byComputing
  | Succ k => byComputing
```

```sw fixed
import Std (Nat)

def double (n: Nat): Nat := n + n

theorem notFound ∀ (n: Nat): double n = n + n := match h: n + n with
  | Zero => byComputing
  | Succ k => byComputing
```

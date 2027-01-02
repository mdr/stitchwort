# 10. Proofs

A test checks that a program does the right thing for one input. A **theorem** states that it does for every input, and the compiler checks the proof. This chapter explains how to write them, without assuming you've done it before.

## Statements are types

A theorem looks like a definition: a name, parameters, a type, and a body. The type is the statement, and the body is the proof:

<!-- snippet: proofs.sw#byComputing -->
```stitchwort
def double (n: Nat): Nat := n + n

theorem doubleFour: double 4 = 8 := byComputing

theorem zeroPlus ∀ (n: Nat): 0 + n = n := byComputing
```

`double 4 = 8` is a type whose values are proofs that `double 4` equals `8`. `byComputing` is the proof that a thing equals itself, and the checker accepts it when both sides **compute** to the same value. (Lean writes it `rfl`, and Agda, Idris and Rocq `refl`; Stitchwort names its proof words for what they do, and if you write another system's word, such as `rfl`, `omega`, `exfalso` or `Eq.symm`, the error's note gives Stitchwort's.) `double 4` computes to `8`, so `byComputing` proves the first theorem.

The second is about every `n`, and `byComputing` still works, because `+` is defined by recursion on its first argument: `0 + n` computes to `n` without knowing what `n` is. When `byComputing` fails, the message shows what each side computed to:

<!-- snippet: errors/rfl.sw -->
```stitchwort
def double (n: Nat): Nat := n + n

theorem doubleFour: double 4 = 9 := byComputing
```

<!-- output: check errors/rfl.sw -->
```text
[E-REFL] Error: `byComputing` can't prove this
   ╭─[ errors/rfl.sw:3:37 ]
   │
 3 │ theorem doubleFour: double 4 = 9 := byComputing
   │                                     ─────┬─────
   │                                          ╰─────── `double 4` and `9` aren't equal
   │
   │ Note 1: this statement is false:
   │         `double 4 = 9` is false:
   │           left:  8
   │           right: 9
   │
   │ Note 2: computing the left side gives `8`
   │
   │ Note 3: `byComputing` proves `a = b` only when both sides compute to the same value
───╯
1 error: in `doubleFour`
```

The last note comes from a **counterexample search**: when a proof fails, the checker also tries the statement itself on inputs, small ones first, then random ones. Here there are no inputs to try, and the statement computes to false, so no proof could work. A search that finds nothing says nothing. The random inputs include the numbers your program compares against, and one either side of each, so a price band that ends at 20,000 is tried at 19,999, 20,000 and 20,001. If none of those is a counterexample, the checker works back from the statement: it runs it on an input it doesn't know yet and fills in what the run asks for, which finds a text that your parser accepts. And a hypothesis that says what a call gave, `(shown: shownTo world user id = Ok parcel)`, is met by running the call and taking `parcel` from its answer, so a statement about what a service answers under its handlers is tried on what it did answer.

A value of a type with one constructor **is its fields**, even when it's unknown: a record, a pair, or any type written with one `|` constructor, as long as it isn't recursive and has a field that isn't a proof. So a function that takes such a value apart computes on an unknown one, and a value equals the one built from its own fields, both by computing:

<!-- snippet: proofs.sw#fields -->
```stitchwort
type Point = { x: Int, y: Int }

def mirror: Point → Point
  | { x, y } => { x = y, y = x }

theorem mirrorTwice ∀ (p: Point): mirror (mirror p) = p := byComputing

def flip: (a, b) → (b, a)
  | (first, second) => (second, first)

theorem flipFirst ∀ (pair: (Nat, Text)): (flip pair).fst = pair.snd := byComputing

theorem pairOfHalves ∀ (pair: (Nat, Text)): (pair.fst, pair.snd) = pair := byComputing
```

There's no need to split `p` or `pair` into its fields by hand first. Two different unknowns are still different: `p = q` needs a proof that their fields are equal, such as `Point.ext p q xEq yEq`.

Two proofs of the same statement are interchangeable: the checker treats them as equal, so a function that takes a proof gives the same result whichever proof it is handed. A theorem is erased when the program runs: it costs nothing. In a project, `stitchwort run` doesn't even check the namespaces it doesn't need, which is why proofs usually have a namespace of their own.

## Induction is recursion

`n * 1 = n` is true, but `byComputing` can't prove it for an unknown `n`: `*` recurses on its first argument, and `n` isn't a known number. (`n + 0 = n` and `n + 1 = Succ n` do hold by computing: `+` is special, and computes on its second argument too when the first is unknown.) The proof goes by cases on `n`, like a function with arms. A theorem's variables go before the colon, like a function's parameters, and a proof by cases is a `match` on them (the house style for theorems, D3470; a `def` keeps its arms; a theorem that still starts with `∀` after the colon gets the warning `L-THEOREM-BINDERS`, and the editor offers "Move ∀ variables before the colon"). The header of a theorem with explicit parameters reads `theorem timesOne ∀ (n: Nat): …`: the `∀` is only a reading aid ("for all `n`"), the same theorem without it, and `stitchwort fmt` writes it for you (D3472):

<!-- snippet: proofs.sw#induction -->
```stitchwort
theorem timesOne ∀ (n: Nat): n * 1 = n := match n with
  | Zero => byComputing
  | Succ k => Eq.cong Succ (timesOne k)
```

In the `Zero` arm the statement is `0 * 1 = 0`, which computes. In the `Succ k` arm it is `Succ k * 1 = Succ k`, which computes to `Succ (k * 1) = Succ k` (`Succ k * 1` is `1 + k * 1`, which messages write `k * 1 + 1`: a sum stuck on an unknown is shown with its number last). The recursive call `timesOne k` proves `k * 1 = k`: this is the induction hypothesis, and calling the theorem on a smaller value is how induction is written. The compiler checks that it terminates, like any recursion. `Eq.cong Succ` turns `x = y` into `Succ x = Succ y`.

The skill is in reading what each case needs. Using the induction hypothesis directly gives a message that shows it:

<!-- snippet: errors/induction.sw -->
```stitchwort
import Std (Eq)

theorem timesOne ∀ (n: Nat): n * 1 = n := match n with
  | Zero => byComputing
  | Succ k => timesOne k
```

<!-- output: check errors/induction.sw -->
```text
[E-TYPE-MISMATCH] Error: type mismatch
   ╭─[ errors/induction.sw:5:15 ]
   │
 5 │   | Succ k => timesOne k
   │               ─────┬────
   │                    ╰────── expected `k * 1 + 1 = Succ k`, but this has type `k * 1 = k`
───╯
1 error: in `timesOne`
```

## Goals: `?`

You don't have to know what a case needs before writing it. Put `?` where a proof (or any expression) is missing, and the checker reports the **goal**: the names in scope with their types, and after `⊢`, what has to go there (the outputs in this chapter are from `stitchwort check --strict`, which makes an open goal an error; without `--strict` the same message is a warning and `check` passes):

<!-- snippet: errors/hole.sw -->
```stitchwort
import Std (Eq)

theorem timesOne ∀ (n: Nat): n * 1 = n := match n with
  | Zero => byComputing
  | Succ k => ?
```

<!-- output: check --strict errors/hole.sw -->
```text
[GOAL] Goal: in `timesOne`
   ╭─[ errors/hole.sw:5:15 ]
   │
 5 │   | Succ k => ?
   │               ┬
   │               ╰── k: Nat
   │                   ⊢ Succ k * 1 = Succ k
   │                     computes to k * 1 + 1 = Succ k
───╯
1 goal open
```

A declaration with a `?` isn't an error, but it isn't finished either: it is checked assuming the goal holds, and so is what uses it, so a mistake in them shows now, but none of them is finished, and `audit` fails them until every goal is closed. `check` reports each open goal as a warning and passes, so you can keep working; `stitchwort check --strict`, or `check: open-goals: error` in the project's `stitchwort.yaml`, makes each an error and `check` fails, which is how to be sure nothing is left.

`stitchwort run` and `build` go ahead with a program that has holes too, after a warning listing them. A `?` standing for a proof is erased when the program runs, so it costs nothing, but its statement may be false: a cast along a proof that relies on a `?` (a `J`, a `rewrite` in a function's code, or a `match` on a proof of a proposition with indices) stops the run there if it is reached, with ``reached `?` at …``, as a `?` standing for data does, rather than treating a value as the wrong type.

`check` says what depends on the goals, in the same breath as it counts them. A declaration that *relies on* a goal was checked, assuming the goal holds; one that has to compute through a `?` (`half 1 = 0` by `byComputing`, while `half`'s `Succ` case is still `?`) *can't be checked until the goal is filled*, so it wasn't checked at all, and `check` names it and the goal it waits for:

```text
2 goals open, reported as warnings (`--strict` or `check: open-goals: error` makes them errors); `stitchwort audit` fails what relies on them
3 declarations rely on open goals, checked assuming they hold (`stitchwort goal` lists them)
1 declaration can't be checked until a goal is filled (not checked at all):
  Demo.halfOne  needs `half`'s goal (src/Demo/Demo.sw:11:17)
```

`stitchwort goal`, with no `--at`, lists every open goal with what relies on it, and `stitchwort audit` fails each of them and names the goal. A definition with a `?` has equation lemmas (`half.eq1`, `half.eq2`) too, and they are unfinished as well. You can state a lemma with `?` as its proof and use it in the main theorem first, then come back to it. The editor says the same on the names of declarations: a hint (faint dots) on one that relies on a goal, "relies on an open goal: `addComm`'s (demo/src/Demo.sw:3:46)", and an information mark on one that can't be checked until a goal is filled. What relies on a declaration with an error has no mark, but hover on its name, or the Goals panel, says so. In the editor, the goal shows on hover, and "Stitchwort: Show Goals" opens a panel that follows the cursor. It works anywhere in a file, not only on a `?`: put the cursor in a proof, on an arm's body or a step of a `calc`, and it shows the names in scope and `⊢` what that expression has to prove. In program code it shows `expected T` instead, or `has type T` where nothing was expected. Moving the cursor updates the panel after a short pause (about a third of a second, longer in a big file); until then the last answer stays, and where there is nothing to show (a comment, a pattern, a signature) it is kept, dimmed.

The goal is shown as you wrote it, with the values of the case put in. When it computes to something that prints differently, a second line says so, dimmed in the editor: in the `Rock` arm of a proof that `beats m m = False`, the goal reads `⊢ beats Rock Rock = False`, then `computes to False = False`; a goal `0 < 1` reads `⊢ 0 < 1`, then `computes to True = True`. The first line is the statement you are proving; the second is what `byComputing` and the checker see. Hypotheses are shown the same way: a fact `deep: depthAt k (grow 2 (Leaf x)) = k` keeps the call `grow 2 (Leaf x)`, with what it computes to on the line under it. A computed form over 240 characters gets no line, since its first part alone wouldn't help.

## Proofs about lists

The same pattern works for any recursive type. A proof about lists has a `[]` case and a `[x, ..rest]` case:

<!-- snippet: proofs.sw#lists -->
```stitchwort
def mapList (f: a → b): List a → List b
  | [] => []
  | [x, ..rest] => [f x, ..mapList f rest]

theorem lengthMapList ∀ (f: a → b) (xs: List a): (mapList f xs).length = xs.length := match xs with
  | [] => byComputing
  | [x, ..rest] => Eq.cong Succ (lengthMapList f rest)
```

`(mapList f xs).length` in the `[x, ..rest]` case computes to `Succ (mapList f rest).length`, so `Eq.cong Succ` of the hypothesis is the proof.

## A relation defined by cases

Some facts hold because of one of several reasons, and a reason can rest on another fact of the same kind: there is a way from `a` to `c` if there is one step, or a step to `b` and a way on from there. That is a `type` whose result is `Prop`, with one constructor for each reason. The arguments that vary come after the colon:

<!-- snippet: proofs.sw#relation -->
```stitchwort
def Next (low high: Nat): Prop := high = low + 1

-- A way from one number to another, of one step or more.
type Reaches (edge: Nat → Nat → Prop): (from to: Nat) → Prop =
  | Directly (from to: Nat) (step: edge from to): Reaches edge from to
  | Through (from middle to: Nat) (step: edge from middle) (more: Reaches edge middle to): Reaches edge from to

theorem twoSteps: Reaches Next 0 2 := Through 0 1 2 byComputing (Directly 1 2 byComputing)
```

A constructor builds a proof, and is given what its reason needs. A `match` on a proof goes by cases on the reason, and a theorem may call itself on a proof that was a part of the one it was given, here `more`. That is induction on how the fact came to be:

<!-- snippet: proofs.sw#relation-cases -->
```stitchwort
theorem goesUp ∀ [low high: Nat] (way: Reaches Next low high): low < high := match way with
  | Directly _ _ step => rewrite step then arithmetic
  | Through _ _ _ step more =>
    let beyond := goesUp more
    rewrite step at beyond then arithmetic
```

A function to `Bool` is still the better way to state a fact that a program can work out ([Decisions and facts](#decisions-and-facts)). A relation is for one that has choices in it, several ways to reach the same conclusion.

## Rewriting and chains

`rewrite p then t` uses an equation `p: a = b` to replace `a` with `b` in the goal, then proves what's left with `t`. With no `then`, what's left must hold by computing. Several rules are applied in order:

<!-- snippet: proofs.sw#rewrite -->
```stitchwort
theorem swapTimesOne ∀ (a b: Nat): (a + b) * 1 = b + a := rewrite Nat.mulOne (a + b), Nat.addComm a b
```

`Nat.mulOne (a + b)` turns `(a + b) * 1` into `a + b`, and `Nat.addComm a b` turns `a + b` into `b + a`, leaving `b + a = b + a`. The library's lemmas are named after what they say: `Nat.addComm`, `Nat.addAssoc`, `List.lengthMap`, `List.lengthAppend`. `rewrite <- p` rewrites from right to left, and `rewrite p at h` rewrites the type of a hypothesis `h` instead of the goal. `rewrite` also goes inside a function passed as an argument, through the congruence lemma of the function it is passed to: `rewrite Nat.mulOne _` proves `List.map xs (x => x * 1) = List.map xs (x => x)` by `List.mapCong`, with `_` standing for `x`. Arguments left off a rule's end are filled in the same way, and a premise the rule needs, such as `x <= n` for `Nat.addSubCancel x n`, is proved by a hypothesis or by `arithmetic`; inside `(0 ..< n).sumBy f` the congruence lemma also says that `x` is below `n`, which proves it, so `rewrite Nat.addSubCancel` turns `x + (n - x)` into `n` there.

`rewrite repeatedly [rules]` is `rewrite` on repeat. It uses each rule wherever it fits, in turn, in the order listed, until none fits, and then closes what is left: by computing, or by a hypothesis of that type (or two that contradict each other):

<!-- snippet: proofs.sw#rewrite-repeatedly -->
```stitchwort
theorem regroup ∀ (xs ys zs: List Nat): ((xs ++ ys) ++ zs) ++ [] = xs ++ (ys ++ zs) :=
  rewrite repeatedly [List.appendAssoc, List.appendNil]

theorem joined ∀ (xs ys: List Nat) (h: xs ++ ys = ys): (xs ++ []) ++ ys = ys := rewrite repeatedly [List.appendNil]
```

A rule is anything `rewrite` takes: a lemma with its arguments left open, a hypothesis, a `Bool` fact (which rewrites its test to `True`), the denial of one (`absent: x ∉ s`, for a set `s`, rewrites `x ∈ s` to `False`), or `<- p`; a definition's name, `f`, is one step of `f`. There is no default set of rules: every `rewrite repeatedly` lists its own, so a proof means the same thing until something it names changes. A rule that would fit its own result again forever, such as `Nat.addComm`, is refused; reordering a sum is `algebra`'s job. With `then t`, `t` proves what the rules leave, and `then ?` shows it as a goal. Since what is left depends on the rules, follow it with a closer that doesn't depend on its exact shape (`arithmetic`, `cases`) or state it (`then (t: P)`); otherwise the compiler warns. `stitchwort goal --at` on a rule shows each rewrite it made, before and after.

Rules used together often can be named once, with a `rules` declaration, and listed by that name, alone or beside others. A set may name other sets. `rewrite repeatedly [rules] at h then t` rewrites the hypothesis `h` instead of the goal, as `rewrite … at h` does:

<!-- snippet: proofs.sw#rule-sets -->
```stitchwort
rules appends := [List.appendAssoc, List.appendNil]

theorem regroupFrom ∀ (xs ys zs: List Nat) (h: ys = zs): (xs ++ ys) ++ [] = xs ++ zs := rewrite repeatedly [h, appends]

theorem fromFact ∀ (xs ys: List Nat) (h: (xs ++ ys) ++ [] = [1]): xs ++ ys = [1] :=
  rewrite repeatedly [appends] at h then h
```

A set's rules are looked for only where the goal shows them, not in what it computes to, which keeps a large shared set cheap; a rule that has to be found by computing goes in the call itself.

A listed rule (or a set) that never rewrote anything gets a warning, so lists stay honest. And `stitchwort check --expand-repeatedly` replaces each `rewrite repeatedly` in a file by the plain `rewrite` steps it made, for a proof that mustn't change when a set does.

`calc` writes a proof as a chain of steps, each with its own justification, like a calculation on paper. The chain may mix `=`, `<=` and `<`:

<!-- snippet: proofs.sw#calc -->
```stitchwort
theorem chain ∀ (a b c: Nat) (ab: a = b) (bc: b ≤ c) (small: c < 10): a < 10 := calc a
  _ = b := ab
  _ ≤ c := bc
  _ < 10 := small
```

A step with no proof is proved by computing.

A chain of propositions, each equivalent to the next, is a `calc` of `↔` (or `<->`) steps. Every expression in a `calc` is written above comparisons, so a proposition with `=`, `<` or `∈` in it goes in brackets:

<!-- snippet: proofs.sw#calc-iff -->
```stitchwort
theorem memChain ∀ (x: Nat) (xs ys: List Nat) (same: x ∈ xs ↔ x ∈ ys) (small: x ∈ ys ↔ x < 3): x ∈ xs ↔ x < 3 :=
  calc (x ∈ xs)
    _ ↔ (x ∈ ys) := same
    _ ↔ (x < 3) := small
```

`=` steps between propositions mix with `↔` steps, but `↔` doesn't mix with `<` or `<=`: one chain is about propositions or about numbers.

Write a chain of equalities (or of `↔`) as a `calc`, not as `Eq.trans` nested inside `Eq.trans`: the `calc` names every term the proof passes through, and `check` warns (`L-PROOF-CHAIN`) on a nested `trans`, however it is laid out; the editor's quick fix writes the `calc` for you. In the same way, a `rewrite` that runs more than about three rules, or whose result a later step uses, goes through a `let` that states the fact it reaches:

A `rewrite` closes the goal by computing by itself, so `rewrite h then byComputing` is written `rewrite h` (`L-REWRITE-THEN-COMPUTING`), and `rewrite a then rewrite b` is `rewrite a, b` (`L-REWRITE-JOIN`); the editor offers both fixes.

<!-- snippet: proofs.sw#stated -->
```stitchwort
theorem swappedSum ∀ (a b c: Nat): (a + b) * 1 + c = b + a + c :=
  let swapped: (a + b) * 1 = b + a := rewrite Nat.mulOne (a + b), Nat.addComm a b
  rewrite swapped
```

A change to one of the rules then breaks at the stated fact, with its goal to compare, and the rest of the proof is unaffected. A theorem whose proof runs over about 15 lines ends its `--|` doc with the proof idea in a sentence or two (the induction, the key lemma, the invariant), not a narration of the steps.

## Arithmetic: `arithmetic`

For statements in linear arithmetic over `Nat` and `Int` (`+`, `-`, comparisons, multiplication, division and remainder by a constant, `n.toInt`), `arithmetic` finds the proof itself, using every fact in scope:

<!-- snippet: proofs.sw#arithmetic -->
```stitchwort
theorem roomForOne ∀ (x y: Nat) (before: x < y) (limit: y ≤ 10): x + 1 ≤ 10 := arithmetic

theorem twiceIsDouble ∀ (n: Nat): double n = 2 * n := arithmetic

theorem stepBack ∀ (n: Nat) (x: Int) (h: x < n.toInt): x - 1 < n.toInt - 1 := arithmetic

theorem thirdOfTriple ∀ (k: Int): (3 * k) / 3 = k := arithmetic

theorem sizeOfSum ∀ (x y: Int): (x + y).natAbs ≤ x.natAbs + y.natAbs := arithmetic
```

On `Int`, an unknown may be negative, while `n.toInt` of a `Nat` is known to be at least 0, so `Nat` and `Int` facts mix; `x / 3` and `x % 3` are unknowns with `3 * (x / 3) + x % 3 = x` and `0 ≤ x % 3 < 3`. `x.natAbs`, the size of `x`, is known to be `x` or `0 - x`, so `(x + y).natAbs ≤ x.natAbs + y.natAbs` is `arithmetic` too, and `x.toNat` to be `x`, or 0 where `x` is negative. If the facts contradict each other, `arithmetic` proves any goal, not only an arithmetic one. `arithmetic [p, q]` adds the facts `p` and `q`, such as lemmas applied to arguments. A record in scope that carries proofs brings them along: with a `d: Dial 9` in scope, where `type Dial (highest: Nat) = { position: Nat, inRange: position <= highest }`, `arithmetic` proves `d.position <= 9` without being handed `d.inRange`. A type that holds just one number is read as that number: with `due < today` and `today ≤ later` in scope, all three `Date`s, `arithmetic` proves `due < later`, and it does the same for an `Instant`, a `Duration` or your own `type Metres = { count: Nat }`. Anything that isn't linear arithmetic (`x * y`, `xs.length`, a function call) is treated as an unknown number, though a field of a record written out, `{ row = 1, column = 0 }.row`, is computed first.

Comparisons may be joined with `&&`, `||` and `not`, as `Bool`s (`(a == b || a < c) = True`) or as propositions (`p ∨ q`, `p ∧ q`, `¬p`), and `==` and `!=` on numbers count as comparisons. A fact that is a disjunction is split into its two cases, each proved separately, when the other facts aren't enough (up to 8 splits); a goal that is one is proved by cases on one side, the other side proved where it fails, and a side may be made of several comparisons, `n < 10 ∨ (10 ≤ n ∧ n < 20)`:

<!-- snippet: proofs.sw#omega-logic -->
```stitchwort
def isNeighbour (a b: Nat): Bool := a + 1 == b || b + 1 == a

theorem neighboursDiffer ∀ (a b: Nat) (near: isNeighbour a b = True): a != b := arithmetic

theorem nearZero ∀ (a: Nat) (h: a ≤ 1): a = 0 ∨ a = 1 := arithmetic
```

When `arithmetic` fails, it says which facts it used and gives values that satisfy them but not the goal, which usually points at the missing fact:

<!-- snippet: errors/omega.sw -->
```stitchwort
theorem roomForOne ∀ (x y: Nat) (before: x ≤ y) (limit: y ≤ 10): x + 1 ≤ 10 := arithmetic
```

<!-- output: check errors/omega.sw -->
```text
[E-ARITHMETIC] Error: `arithmetic` can't prove `x ≤ 9`
   ╭─[ errors/omega.sw:1:80 ]
   │
 1 │ theorem roomForOne ∀ (x y: Nat) (before: x ≤ y) (limit: y ≤ 10): x + 1 ≤ 10 := arithmetic
   │                                                                                ─────┬────
   │                                                                                     ╰────── an integer model of the arithmetic abstraction satisfies the facts and the goal's negation
   │
   │ Note 1: this statement is false; a counterexample:
   │           x = 10
   │           y = 10
   │         `x ≤ y` holds
   │         `y ≤ 10` holds
   │         `x + 1 ≤ 10` is false
   │
   │ Note 2: facts: `x ≤ y` (before), `y ≤ 10` (limit)
   │
   │ Note 3: atoms: `x`, `y`
   │
   │ Note 4: an integer model of the arithmetic abstraction (it may not be a real counterexample): x = 10, y = 10
───╯
1 error: in `roomForOne`
```

With `x = 10`, `x + 1 <= 10` is false: the hypothesis needs to be `x < y`. Note 3 is `arithmetic`'s own model, which may not be real; Note 4 is from the counterexample search, which ran the statement on those values and found every hypothesis true and the conclusion false, so the theorem as written is false.

## Algebra: `algebra`

`arithmetic` doesn't multiply unknowns together. For an equation that holds by the laws of `+` and `*` (`x * y = y * x`, multiplying out brackets), `algebra` multiplies both sides out, collects like terms, and checks that they match. It works over `Nat`, `Int`, `Mod n` and any other type with a `CommutativeRing` instance (below), and treats anything else (`xs.length`, `a - b` between `Nat`s, a function call) as an unknown. `algebra [h]` also uses the equation `h`:

<!-- snippet: proofs.sw#ring -->
```stitchwort
theorem squareOfSum ∀ (a b: Nat): (a + b) * (a + b) = a * a + 2 * a * b + b * b := algebra

theorem areaGrows ∀ (w h: Nat): (w + 1) * (h + 1) = w * h + w + h + 1 := algebra

theorem pairCount ∀ (n p: Nat) (twice: p + p + n = n * n): (n + p) + (n + p) + Succ n = Succ n * Succ n :=
  algebra [twice]
```

When the two sides differ, the error shows both multiplied out, and the difference:

<!-- snippet: errors/ring.sw -->
```stitchwort
theorem squareOfSum ∀ (a b: Int): (a + b) * (a + b) = a * a + b * b := algebra
```

<!-- output: check errors/ring.sw -->
```
[E-ALGEBRA] Error: `algebra` can't prove `(a + b) * (a + b) = a * a + b * b`
   ╭─[ errors/ring.sw:1:72 ]
   │
 1 │ theorem squareOfSum ∀ (a b: Int): (a + b) * (a + b) = a * a + b * b := algebra
   │                                                                        ───┬───
   │                                                                           ╰───── the two sides are different polynomials
   │
   │ Note 1: this statement is false; a counterexample:
   │           a = 1
   │           b = 1
   │         `(a + b) * (a + b) = a * a + b * b` is false at those values:
   │           left:  4
   │           right: 2
   │
   │ Note 2: left:  a * a + 2 * a * b + b * b
   │
   │ Note 3: right: a * a + b * b
   │
   │ Note 4: the left side has `2 * a * b` more
───╯
1 error: in `squareOfSum`
```

A hypothesis can have a coefficient, any `Nat` or `Int` expression, written in front of it: `algebra [4 * h]` uses `h: l = r` as `4 * l = 4 * r`, and `algebra [-h]` uses it turned round. `algebra` then checks that the goal's left side minus its right side is exactly the sum of each coefficient times its hypothesis's `l - r`. A hypothesis written without a `-` is also tried the other way round, so the sign is only needed when you want to say it:

<!-- snippet: proofs.sw#ring-coefficients -->
```stitchwort
theorem scaledUp ∀ (a b: Int) (half: a = 2 * b): 4 * a = 8 * b := algebra [4 * half]

theorem bothScaled ∀ (x y k: Int) (sum: x + y = 10) (gap: x - y = 2): 2 * k * x = 12 * k := algebra [k * sum, k * gap]

theorem turnedRound ∀ (a b: Int) (h: a = b + 1): b - a = -1 := algebra [-h]
```

When the coefficients are wrong, the error shows what is left over:

<!-- snippet: errors/ring-coefficient.sw -->
```stitchwort
theorem scaledUp ∀ (a b: Int) (half: a = 2 * b): 4 * a = 8 * b := algebra [2 * half]
```

<!-- output: check errors/ring-coefficient.sw -->
```
[E-ALGEBRA] Error: `algebra` can't prove `4 * a = 8 * b`
   ╭─[ errors/ring-coefficient.sw:1:67 ]
   │
 1 │ theorem scaledUp ∀ (a b: Int) (half: a = 2 * b): 4 * a = 8 * b := algebra [2 * half]
   │                                                                   ─────────┬────────
   │                                                                            ╰────────── the two sides are different polynomials
   │
   │ Note 1: with the hypotheses `l = r` added, each times its coefficient, the left side plus every `r` against the right side plus every `l`:
   │
   │ Note 2: left:  4 * a + 4 * b
   │
   │ Note 3: right: 2 * a + 8 * b
   │
   │ Note 4: the left side has `2 * a` more and `4 * b` less
   │
   │ Note 5: left over: `2 * a - 4 * b`, the goal's left minus its right, minus each coefficient times its hypothesis's `l - r`; it has to be 0
───╯
1 error: in `scaledUp`
```

`algebra` works the same way in `Mod n`, the numbers that wrap around, and in generic code over any commutative ring: a type with a `CommutativeRing` instance (`import Std (CommutativeRing)`), which says that its `+`, `-` and `*` obey the usual laws, multiplication included in any order. There numerals (a numeral where a ring's type is expected is its `ofNat`, so `3 * a * b` is `Mod.ofNat 3 * a * b`), `Mod.zero`, `Mod.one`, `Mod.ofNat k` and `Mod.pow x k` with a literal `k` of at most 64 are read as the numbers and powers they are, and a coefficient in `algebra [c * h]` is any value of the type:

<!-- snippet: proofs.sw#ring-commutative -->
```stitchwort
theorem butterfly ∀ [n: Nat] (u v w x: Mod n): (u + v * w) * x = u * x + v * w * x := algebra

theorem cube ∀ [n: Nat] (a b: Mod n): Mod.pow (a + b) 3 = Mod.pow a 3 + 3 * a * b * (a + b) + Mod.pow b 3 := algebra

theorem squareFrom ∀ [n: Nat] (a b c: Mod n) (h: a = b + c): a * a = b * b + 2 * b * c + c * c :=
  algebra [(a + b + c) * h]

theorem differenceOfSquares ∀ [auto ring: CommutativeRing c] (a b: c): (a + b) * (a - b) = a * a - b * b := algebra
```

A field is a commutative ring where you can also divide by anything but 0: a type with a `Field` instance (`import Std (Field)`, with one for `Rat`) has the reciprocal `Field.inv`, with `Field.mulInv` saying `x * Field.inv x = Mul.one` when `x ≠ Add.zero`. `algebra` works there too, reading `Field.inv x` as an unknown, so the law comes in as a hypothesis: `c * (Field.inv c * d) = d` is `algebra [d * Field.mulInv c nonzero]`.

`algebra` doesn't reduce the numbers modulo `n`: `x + x + x = Mod.zero` holds in `Mod 3` but isn't an identity of polynomials, so `algebra` refuses it.

`(algebra: a = b)` states the equation, so it can be given to `rewrite`: `rewrite (algebra: i + (p + q) = i + p + q)`.

## Proof by cases: `cases`

Many facts about `Bool`s, `Option`s and `if`s hold because every case works out: check `a = True` and `a = False`, and each side computes to the same thing. `cases` does that for you. At each case it does three things:

1. **Opens the facts.** Every hypothesis, named or not, is a fact. A conjunction gives its parts, an `∃` gives a witness and what it says, and `Some x = Some y` gives `x = y`.
2. **Splits**, only where nothing closes the case: a hypothesis `A ∨ B` into its sides, then what the goal is stuck on (`a` in `a ∨ b`, the `x < lo` in `clamp`'s `if`) as a `match` would, then what a hypothesis waits for.
3. **Closes** each case: by computation, by a hypothesis that can't hold in that case (`h: (a ∧ b) = True` when `a = False`, or one whose decision procedure says it is false), by a hypothesis that is the goal, or, when nothing is left to split, by `arithmetic`.

<!-- snippet: proofs.sw#cases -->
```stitchwort
theorem orComm ∀ (a b: Bool): (a ∨ b) = (b ∨ a) := cases

theorem andLeft ∀ (a b: Bool) (h: (a ∧ b) = True): a = True := cases

def clamp (lo hi x: Nat): Nat :=
  if x < lo then lo
  else if hi < x then hi
  else x

theorem clampBelow ∀ (lo hi x: Nat) (ordered: lo ≤ hi): clamp lo hi x ≤ hi := cases
```

An `∃` in a hypothesis is opened too, when nothing else closes the case: `cases` names the witness and adds what the hypothesis says about it; here the fact puts `m + 1` in place of `n`, and the goal computes.

<!-- snippet: proofs.sw#cases-exists -->
```stitchwort
theorem successorPositive ∀ (n: Nat) (h: ∃ (m: Nat) => n = m + 1): n > 0 := cases
```

Two values made by the same constructor are equal only when their fields are, so from `h: Some x = Some y` `cases` learns `x = y`, and puts `x` in place of `y` in the goal and in the other hypotheses:

<!-- snippet: proofs.sw#cases-constructors -->
```stitchwort
theorem someSame ∀ (f: Nat → Nat) (x y: Nat) (h: Some x = Some y): f x = f y := cases
```

A goal that is a conjunction or a record of proofs is closed part by part, an `↔` as its two directions and an `∨` by a side that closes without a split. A hypothesis `f: a → b` is applied once to a hypothesis `a`, each premise in turn for `a → b → c`; a chain of them is `byFacts` (below):

<!-- snippet: proofs.sw#cases-parts -->
```stitchwort
type Between (low n high: Nat): Prop = { above: low ≤ n, below: n ≤ high }

theorem betweenOf ∀ (low n high: Nat) (inside: (low <= n && n <= high) = True): Between low n high := cases

theorem modusPonens ∀ (a b c: Prop) (f: a → b → c) (x: a) (y: b): c := cases
```

A goal that is an `↔` is closed as its two directions, each under the premise it introduces:

<!-- snippet: proofs.sw#cases-iff -->
```stitchwort
theorem andSwap ∀ (p q: Prop): p ∧ q ↔ q ∧ p := cases
```

`cases then t` tries the proof `t` in each case first, for the cases that `cases` can't close alone. When a case can't be closed, the error names it by its splits and shows what that case knows:

<!-- snippet: errors/cases.sw -->
```stitchwort
theorem atMostTwo ∀ (a: Bool) (n: Nat) (h: (a ∧ n ≤ 3) = True): n ≤ 2 := cases
```

<!-- output: check errors/cases.sw -->
```
[E-CASES] Error: `cases` couldn't close the case it reached by the splits (n <= 2) = False
   ╭─[ errors/cases.sw:1:74 ]
   │
 1 │ theorem atMostTwo ∀ (a: Bool) (n: Nat) (h: (a ∧ n ≤ 3) = True): n ≤ 2 := cases
   │                                                                          ──┬──
   │                                                                            ╰──── this `cases`
   │
   │ Note 1: this statement is false; a counterexample:
   │           a = True
   │           n = 3
   │         `(a && n <= 3) = True` holds
   │         `n ≤ 2` is false
   │
   │ Note 2: h: n ≤ 3
   │
   │ Note 3: `a` is replaced by `True`: an equation `cases` took apart says they are equal
   │
   │ Note 4: goal: False = True
   │
   │ Note 5: the goal isn't stuck on anything `cases` can take apart, and neither `byComputing`, a contradiction, a hypothesis, `arithmetic` nor deciding it (as `byDecision` does) proves it
───╯
1 error: in `atMostTwo`
```

Here the case with `a` true and `n ≤ 2` false is a real counterexample, `n = 3`: the hypothesis should say `n ≤ 2`.

When nothing else is left, `cases` takes apart a list that the goal waits for, once, and splits a number that a definition matches against numbers into those numbers and the rest (a character pattern is one, on the character's code):

<!-- snippet: proofs.sw#cases-once -->
```stitchwort
def total: List Nat → Nat
  | [] => 0
  | [x, ..rest] => x + total rest

def dropLeadingZero: List Nat → List Nat
  | [0, ..rest] => rest
  | other => other

theorem dropKeepsTotal ∀ (xs: List Nat): total (dropLeadingZero xs) = total xs := cases

def isSpace: Char → Bool := matches
  | ' '
  | '\t'

theorem spaceIsSmall ∀ (c: Char) (space: isSpace c = True): c.toNat ≤ 32 := cases
```

What `cases` never does: use a lemma it wasn't given (`cases then byFacts [lemma]`), choose a witness for an `∃` goal (`(w, cases)`), unfold a definition that doesn't compute, chain implications (`byFacts`), or do induction: it never takes apart a part of what it took apart (`rest` after `xs = [x, ..rest]`), and the error says so. It stops at 64 cases; a `cases` that fails tries once more, splitting hypotheses first, with up to 256.

When you know what the proof splits, say so: `cases x then t` splits exactly `x` (and `cases x, y then t` splits `x`, then `y`), and nothing else. Data is split into its constructors and a hypothesis `A ∨ B` into its two sides. Each name is looked at when its turn comes, so `cases shape, connects` splits `connects` once `shape` has made it an `∨`. Where the goal is still stuck on a field of a split (`o` once `edge` is `Plain o`), that field is split too, and in `t` the named value stands for the case's constructor. It is the way out when plain `cases` splits something the proof doesn't need and runs out of cases:

<!-- snippet: proofs.sw#cases-named -->
```stitchwort
def bonus (lit: Bool) (n: Nat): Nat := if lit then n + 2 else n + 1

theorem bonusGrows ∀ (lit: Bool) (n: Nat): n < bonus lit n := cases lit then arithmetic

theorem smallSum ∀ (n: Nat) (h: n = 1 ∨ n = 2 ∨ n = 4): n + n ≤ 8 := cases h then arithmetic
```

**When `cases` is slow to fail.** A closer that finds the goal costs milliseconds; a goal that nothing closes goes to splitting, and that is where the time goes. `cases` splits what the goal is stuck on, then the fallbacks, up to 64 cases and then a second try of 256, or until it has taken 20 million evaluation steps, about a few seconds. So a `cases` that can't succeed fails fast only when the goal is stuck on nothing it can split (`E-CASES` at once), or when small values show that it is false in a case left open, and that case is the error; a goal that waits on data, such as a call on a record whose fields are long texts, can take seconds to end in `E-CASES-BUDGET`. That matters most for `cases` given as an argument, `f x cases`, which is tried wherever the argument's type is known: a wrong one there costs its whole budget. Before reaching for it, make sure the fact is a hypothesis, a part of one, or follows by splitting a little; when `cases` runs long, name the splits (`cases x then t`), give the fact (`byFacts`, or the term), or split by hand with `match`. When it ran out inside a helper that performs abilities (it went into the helper's own `match`, or took the call apart as `Done` and `Call`), a note offers `match reify (() => helper …) with` on that call: a split on what the call did ([Proofs about effectful code](#proofs-about-effectful-code)). In one measured proof, a `cases` argument whose fact it couldn't find took 9.6 s to fail, where the hand term took 23 ms and the `cases`, once it found the fact, 0.5 s.

## From the facts: `byFacts`

Some goals need no splitting at all: they follow from what is in scope, by taking facts apart and applying them. `byFacts` does that. It introduces the goal's `→` and `∀`, takes every fact apart (an `∧` into its sides, `(a && b) = True` into its parts, a record of proofs into its fields, an `∃` into its witness and fact), splits the goal into its parts the same way, and closes each part by computing, by a fact, or by applying a fact or a lemma you list in brackets, whose premises it proves in turn, three deep:

<!-- snippet: proofs.sw#facts -->
```
theorem chained ∀ (a b c d: Prop) (f: a → b) (g: b → c) (k: c → d) (x: a): d := byFacts

theorem applyToPart ∀ (a b c: Prop) (h: a ∧ b) (f: a → c): c ∧ b := byFacts

theorem lessTrans ∀ (a b c: Nat) (ab: a < b) (bc: b < c): a < c := arithmetic

theorem viaMiddle ∀ (x y z: Nat) (h: x < y ∧ y < z): x < z := byFacts [lessTrans]
```

In the `else` of `if h: p n then … else …`, `h: ¬(p n = True)` counts as `p n = False` too, for a rule that asks for it.

It never guesses: `lessTrans`'s `b` appears in neither the goal nor the call, and is fixed only because `h.left` says `x < y`. An `∃` in the goal is closed the same way: by a witness that a fact fixes, or that the shape of its equation leaves alone, as `Some k = Some x` leaves `k` for `x`. It never splits data or an `∨` either, so it fails fast; when a case split is what's needed, that's `cases`, and `cases then byFacts` does both. When it fails, the error shows each part of the goal it left open and the facts that came nearest; `byFacts then ?` shows those parts as goals. `stitchwort check --expand-facts` writes each `byFacts` back as the term it found (`k (g (f x))`, `Both (f h.left) h.right`).

## Induction that follows a function

Induction on a list or a number is induction on the type. A function with an `if` in it has more cases than its type does: one for each branch. Every recursive function comes with an **induction principle** shaped like its own equations, and `match induct (f args)` proves a statement about a call of `f` by it. The goal is worked out from the statement, so the proof has one alternative for each branch of `f`, named after its equation (`eq2IfTrue` is the true branch of the `if` in arm 2), and each gets the variables of the branch, the fact the branch was taken under, and an induction hypothesis for each recursive call:

<!-- snippet: proofs.sw#induct -->
```stitchwort
def countAbove (k: Nat): List Nat → Nat
  | [] => 0
  | [x, ..xs] => if k ≤ x then Succ (countAbove k xs) else countAbove k xs

theorem countAboveLe ∀ (k: Nat) (xs: List Nat): countAbove k xs ≤ xs.length := match induct (countAbove k xs) with
  | eq1 => arithmetic
  | eq2IfTrue y ys h ih => ih
  | eq2IfFalse y ys h ih => arithmetic

theorem skipsSmall ∀ (k x: Nat) (xs: List Nat) (h: (k <= x) = False): countAbove k [x, ..xs] = countAbove k xs :=
  countAbove.eq2.ifFalse k x xs h
```

Alternatives that share a proof are written as an or-pattern of cases, `| eq2IfTrue y ys h ih | eq2IfFalse y ys h ih => …`: the body is checked once for each case, with that case's own variables and hypotheses (`h` is a different fact in each), so every case binds the same names, with `_` for the ones a case has no use for. An error in the body says which case it was in. The call can be written by dot, `match induct pile.total with`, as `Pile.total pile`:

<!-- snippet: proofs.sw#induct-cases -->
```stitchwort
theorem countAboveLeShared ∀ (k: Nat) (xs: List Nat): countAbove k xs ≤ xs.length := match induct (countAbove k xs) with
  | eq1 => arithmetic
  | eq2IfTrue y ys h ih | eq2IfFalse y ys h ih => arithmetic

type Pile = | Empty | More (weight: Nat) (rest: Pile)

def Pile.total: Pile → Nat
  | Empty => 0
  | More weight rest => weight + Pile.total rest

theorem totalAtLeastZero ∀ (pile: Pile): pile.total ≥ 0 := match induct pile.total with
  | eq1 => arithmetic
  | eq2 weight rest ih => arithmetic
```

The induction hypotheses are about the theorem's other variables as they are. If an inner call gives another value than the whole does, in `walk todo sum = Some out` say, a hypothesis about `out` is no use for it. Put such a variable after the colon, `theorem grows ∀ (todo: List Nat) (sum: Nat): ∀ (out: Nat) => walk todo sum = Some out → sum ≤ out`, and each hypothesis holds for any `out`; the cases then take it, `| eq1 total => out ran => …` (`examples/accept/match-induct-varied-variable.sw`).

`match induct (f args) with ?` (nothing after the `?`) lists every case of `f` with its variables, hypotheses and goal, to start from; copy the case names and binder names it shows into alternatives.

Leaving an alternative as `?` shows what that branch has to prove, and what it can use:

<!-- snippet: errors/induct.sw -->
```stitchwort
def countAbove (k: Nat): List Nat → Nat
  | [] => 0
  | [x, ..xs] => if k ≤ x then Succ (countAbove k xs) else countAbove k xs

theorem countAboveLe ∀ (k: Nat) (xs: List Nat): countAbove k xs ≤ xs.length := match induct (countAbove k xs) with
  | eq1 => arithmetic
  | eq2IfTrue y ys h ih => ?
  | eq2IfFalse y ys h ih => arithmetic
```

<!-- output: check --strict errors/induct.sw -->
```text
[GOAL] Goal: in `countAboveLe`
   ╭─[ errors/induct.sw:7:28 ]
   │
 7 │   | eq2IfTrue y ys h ih => ?
   │                            ┬
   │                            ╰── k: Nat
   │                                xs: List Nat
   │                                y: Nat
   │                                ys: List Nat
   │                                h: k ≤ y
   │                                ih: countAbove k ys ≤ ys.length
   │                                ⊢ countAbove k ys < [y, ..ys].length
   │                                  computes to countAbove k ys ≤ ys.length
───╯
1 goal open
```

The names after the case bind its variables, then the condition it was taken under, then the induction hypotheses. Here `ih` is the statement for the tail `ys`. The goal (`⊢`) shows the statement this case has to prove, as written, and the `computes to` line below it shows what that reduces to. In the true branch the computed goal is the same statement as `ih`, so `ih` is the proof; in the false branch `arithmetic` closes the goal from `ih`. Without `match induct`, the same proof is a function by cases on `xs` that also splits on the `if`.

A recursive call can also sit inside a `match` that isn't the function's last step, as in `ok && (match step owed x with | None => False | Some still => stands still rest)`. Its induction hypothesis then holds only in that alternative, so it takes the alternative's variables and the fact that picked it: `ih: (still: Nat) → step owed x = Some still → …`. In the proof, the same `match hs: step owed x with` gives you `still`, and `ih still byComputing` is the statement for it.

A function can also match on its own recursive call, as in `match count rest with | None => Some x | Some n => Some (n + 1)`. The call is made before either alternative is chosen, so both cases get its induction hypothesis, after the fact that picked them: `count rest = Some n`, then `ih`, the statement for `rest` about `count rest`. The same goes for a call in an `if`'s condition. A call made twice on the way to a case (in the scrutinee and again in the alternative) gives one `ih`, not two. A `match` on several expressions, `match List.head [x], bits rest with | Some b, Some more => … | _, _ => …`, works the same way: the first case takes `([x].head, bits rest) = (Some b, Some more)` and the catch-all takes the fact that the first alternative didn't match, `∀ b more => [x].head = Some b → bits rest ≠ Some more`, each then with `ih` for `bits rest`.

The pieces are theorems you can use directly. Every arm of a definition gets an equation, `f.eq1`, `f.eq2`, …, and every `if` or `match` in tail position inside it gets one for each way through, named for the split (`countAbove.eq2.ifFalse`, `.some`, `.cons`). Each says what a call is when the branch was taken, taking the fact it was taken under as a hypothesis, as `skipsSmall` above does. These are most useful where the call is stuck on a condition, which `byComputing` and `rewrite` can't compute through. The induction principle itself is `f.induct`, and `match induct` is shorthand for applying it. `stitchwort doc f` lists a function's equations, and marks those whose left side is stuck. Not every definition gets them (mutually recursive groups, and arms whose branches can't be stated, say so when named), and a definition that doesn't call itself has no `f.induct`. The rules are in [syntax.md](../syntax.md#generated-equations).

## Cases with conditions

A condition on a case ([chapter 3](03-data.md#conditions-on-cases)) is an `if` as far as proofs go. The arm that has it gets an equation with the condition as its last hypothesis, and each arm below it gets one with the fact that the condition failed:

<!-- snippet: proofs.sw#guard-eqs -->
```stitchwort
def cap (limit: Nat): Nat → Nat
  | n if n <= limit => n
  | _ => limit

theorem capKeeps ∀ (limit n: Nat) (fits: n ≤ limit): cap limit n = n := cap.eq1 limit n fits

theorem capCuts ∀ (limit n: Nat) (over: (n <= limit) = False): cap limit n = limit := cap.eq2 limit n over

def skipThree: Nat → Nat
  | n if n != 3 => n
  | _ => 0

theorem skipThreeKeeps ∀ (n: Nat) (other: n ≠ 3): skipThree n = n := skipThree.eq1 n other

theorem skipThreeDrops: skipThree 3 = 0 := skipThree.eq2 3 byComputing
```

`cap.eq1` has the hypothesis `n ≤ limit` (the comparison's `(n <= limit) = True`), and `cap.eq2` has `(n <= limit) = False`. A condition is stated in the form it is written. Written as a statement, it is that statement, even though the program tests it as a `Bool`: `n != 3` gives `n ≠ 3`, and for the arm below it, `n = 3`. Written as a `Bool` (a comparison, `xs == []`, `a && b`), it is stated as `c = True`, and as `c = False` below; a proof that wants `a && b` as the two facts `a ∧ b` writes `guard.read`. That holds also where the arm uses the conjunction's proof, as in `if i < n && 0 < i => xs.getLt i`: the guard is `(i < n && 0 < i) = True`, and `… = False` below. Equations are still numbered by arm, so a condition adds no name.

`cases` splits at conditions too, so it can work backwards from a hypothesis about a function with guarded arms: every arm but one gives some other result, which contradicts the hypothesis, and in the one left the condition held:

<!-- snippet: proofs.sw#cases-guards -->
```stitchwort
type TokenStart = | WordStart | DigitsStart | OtherStart

def tokenStart: List Char → Option TokenStart
  | [' ', .._] => None
  | [c, .._] if c.isAsciiLetter => Some WordStart
  | [c, .._] if c.isAsciiDigit => Some DigitsStart
  | [_, .._] => Some OtherStart
  | [] => None

theorem wordStartLetter ∀ (c: Char) (rest: List Char)
    (starts: tokenStart [c, ..rest] = Some WordStart):
    c.isAsciiLetter = True :=
  cases
```

A proof can follow a function's arms with the same conditions. In a theorem, a guarded arm refines the goal and the hypotheses as `match` on its condition would: the condition is replaced by `True` in the arm and by `False` in the arms below, so a call stuck on it computes. The arm gets the condition as a fact, and the arms below that it failed, in the same forms as the equations:

<!-- snippet: proofs.sw#guard-refines -->
```stitchwort
theorem capAtMost ∀ (limit n: Nat): cap limit n <= limit := match n with
  | n if n <= limit => arithmetic
  | _ => arithmetic
```

In the first arm the goal is `n ≤ limit`, and in the second `limit ≤ limit`. A `rewrite` by the condition's fact or by `cap.eq1` there finds nothing left to rewrite, and the compiler says so with a warning and a quick fix to drop it.

`match induct` splits at each condition too: the case of a guarded arm knows the condition, and the case of the arms below it knows it failed. The cases are named by arm, `eq1`, `eq2`, `eq3`, and `eq2` and `eq3` each get the fact; leaving `eq2` as `?` shows it:

<!-- snippet: proofs.sw#guard-induct -->
```stitchwort
def countBig: List Nat → Nat
  | [] => 0
  | [x, ..rest] if x > 3 => 1 + countBig rest
  | [_, ..rest] => countBig rest

theorem countBigAtMost ∀ (xs: List Nat): countBig xs ≤ xs.length := match induct (countBig xs) with
  | eq1 => arithmetic
  | eq2 x rest big ih => arithmetic
  | eq3 x rest small ih => arithmetic
```

<!-- snippet: errors/guard-induct.sw -->
```stitchwort
def countBig: List Nat → Nat
  | [] => 0
  | [x, ..rest] if x > 3 => 1 + countBig rest
  | [_, ..rest] => countBig rest

theorem countBigAtMost ∀ (xs: List Nat): countBig xs ≤ xs.length := match induct (countBig xs) with
  | eq1 => arithmetic
  | eq2 x rest big ih => ?
  | eq3 x rest small ih => arithmetic
```

<!-- output: check --strict errors/guard-induct.sw -->
```text
[GOAL] Goal: in `countBigAtMost`
   ╭─[ errors/guard-induct.sw:8:26 ]
   │
 8 │   | eq2 x rest big ih => ?
   │                          ┬
   │                          ╰── xs: List Nat
   │                              x: Nat
   │                              rest: List Nat
   │                              big: 4 ≤ x
   │                              ih: countBig rest ≤ rest.length
   │                              ⊢ 1 + countBig rest ≤ [x, ..rest].length
   │                                computes to countBig rest ≤ rest.length
───╯
1 goal open
```

Not every arm gets an equation. Where the right side computes on the proof of a condition, the equation isn't generated and naming it says why; prove that case by hand, with `f.unfold` or by matching on the condition. An arm that only passes the proof on, where nothing computes on it (as `Fin.ofNatLt n i h` takes `h: i < n`), gets its equation. The rules are in [syntax.md](../syntax.md), under "Guards".

An `if` in a proof splits into cases in the same way, and a case its branch has finished can be written as a line of its own, with no `else`: in a proof there is nothing to carry on with after a branch, so the lines below are the other case, and they know the condition failed. Here `arithmetic` proves `n > 0` from `h: ¬(n = 0)`:

<!-- snippet: proofs.sw#if-line-split -->
```stitchwort
theorem zeroOrPositive ∀ (n: Nat): n = 0 ∨ n > 0 :=
  if h: n = 0 then Inl h
  Inr arithmetic
```

It is `if h: n = 0 then Inl h else Inr arithmetic`, the same proof.

### Arms that match literals

An arm below arms that match numbers, characters or texts gets an equation with a hypothesis for each of them: `keyword.eq3` takes `word ≠ "def"` and `word ≠ "theorem"`. For a known text, `byDecision` proves each. To prove something about every text, decide each literal with `if`, as below, and use the equation for the rest. Splitting the text yourself with a `match` works for the literals' own arms, but the catch-all's cases are then split character by character, where the program's arms may not compute:

<!-- snippet: proofs.sw#literal-arms -->
```stitchwort
type Keyword = | Def | Theorem

-- Written as arms: the proofs below use its equations, `keyword.eq3`.
def keyword (word: Text): Option Keyword := match word with
  | "def" => Some Def
  | "theorem" => Some Theorem
  | _ => None

theorem keywordOther ∀ (word: Text) (notDef: word ≠ "def") (notTheorem: word ≠ "theorem"): keyword word = None :=
  keyword.eq3 word notDef notTheorem

theorem onlyDef ∀ (word: Text) (h: keyword word = Some Def): word = "def" :=
  if isDef: word = "def" then isDef
  else if isTheorem: word = "theorem" then (rewrite isTheorem at h then match Option.someInjective h with | ())
  else (rewrite keywordOther word isDef isTheorem at h then match h with | ())
```

In an arm with a prefix pattern, `| "--" ++ rest =>`, the text matched is the start and `rest`: a goal there shows it as `"--" ++ rest`, and `byComputing` proves `t = "--" ++ rest`, since `"--" ++ rest` computes to the same characters (`examples/accept/text-patterns-prefix.sw`, `startAndRest`).

The same facts are there when you `match` yourself. In a catch-all arm after literal arms, the goal lists what the arm knows, one `≠` line for each literal above it that has no condition (`other ≠ "def"`, `other ≠ "theorem"`), under the arm's own name for the value, and `auto` and `byDecision` prove them, whether the value is a number, a character or a text. So the catch-all can pass them to the equation:

<!-- snippet: proofs.sw#catch-all-facts -->
```stitchwort
theorem otherWord ∀ (word: Text): keyword word = None ∨ word = "def" ∨ word = "theorem" := match word with
  | "def" => Inr (Inl byComputing)
  | "theorem" => Inr (Inr byComputing)
  | other => Inl (keyword.eq3 other byDecision byDecision)
```

An arm above with a condition (`| "def" if loud =>`) gives no line, since the catch-all is reached when the condition fails; and the facts are not hypotheses you can name, so a proof that needs one as a value asks for it with `byDecision` or an `[auto]` parameter, where it is wanted. `arithmetic` uses the ones about numbers by itself.

### One proof for several cases

When several cases have the same proof, write it once. A catch-all after the arms that differ is checked in each case it covers, with the goal and the names refined for that case. An or-pattern does the same for the cases it lists, and its alternatives may bind names, as long as each binds the same ones. The arm is checked as if its proof were written under each alternative, so a name may have a different type in each: below, `same` is `word = "def"` in one alternative and `word = "let"` in the other, and `rewrite same` works for both.

<!-- snippet: proofs.sw#or-pattern-proof -->
```stitchwort
theorem keywordLength ∀ (word: Text) (known: word = "def" ∨ word = "let"): word.length = 3 := match known with
  | Inl same | Inr same => rewrite same
```

Alternatives nest, `| Inl (Inl same | Inr same) =>`, and with an or-pattern in each of two columns the proof is checked for every pair. An error names the alternative it is in and the types of the names there ("this error is in the alternative `Inr same`, where `same: word = "lets"`"), and a `?` in the arm shows each alternative's goal.

## Decisions and facts

`Bool` and statements are different things. `n == 0` is a `Bool`, a value computed at run time. `n = 0` is a statement, a type whose values are proofs. A statement that can be **decided** (equations on types with `==`, comparisons on numbers, `¬`, `∧`, `∨` and `↔` of decidable statements, and `∀ (x ∈ xs) => …` and `∃ (x ∈ xs) => …` of one over a list) can be used as a condition, and then the branches know which way it went:

- `if n != 0 then a else b` makes the fact `n != 0` available in `a`, where an `auto` argument finds it: in `if n != 0 then Nat.modLt x n else …`, the lemma's `[auto ok: n ≠ 0]` is that fact ([chapter 2](02-values-and-definitions.md#dividing-by-zero)).
- The right side of `a && b` knows `a`, and that of `a || b` knows `¬a`, for an `auto` argument and for a proof you write: `n <= 5 && small arithmetic` checks where `small` asks for `n ≤ 6`. The left side has to be a comparison or another statement, not a `Bool` such as `n == 5`, nor a membership such as `n ∈ xs`, which is a `Bool` here: name that in an `if` of its own, `if h: n ∈ xs then …`. When `arithmetic` or `byFacts` fails because of this, a note says what to write.
- `if a && b then …` gives the branch `a ∧ b`, and `auto` uses each part of a conjunction in scope: `if i < xs.length && j < xs.length then xs.getLt i` checks. It uses a fact about a test, such as the `(a && b) = True` a `match` on `a && b` gives, the same way: as what the test reads as (below). (When `b` itself needs the fact from `a`, as in `i < xs.length && xs.getLt i == x`, the branch doesn't get the conjunction.)
- An `if` on a plain `Bool`, such as `a == b` or `a < b ∨ b < a`, gives its branches the fact too when an `auto` argument or an `arithmetic` in them needs it, and so does a guard, `| i if i >= xs.length || i == skip => …`, to its arm and those below. `byFacts` and `cases` don't ask for it: name the fact for those.
- `if h: P then a else b` also names the fact: `h: P` in `a`, and `h: ¬P` in `b`.
- A `match` on an expression gives each arm its equation, named or not: in the `Some first` arm of `match xs.head with`, and below `let Some first := xs.head else fail "empty"`, an `[auto ok: xs.head = Some first]` is that equation. `arithmetic`, `byComputing` and a record literal that leaves out a proof field use it too: below `let Succ _ := xs.length else fail "empty"`, `arithmetic` proves `1 ≤ xs.length`, and below `let True := n < 5 else 0` it proves `n ≤ 10`. So do `auto` and `byFacts`. `match h: xs.head with` names it, for passing it on yourself.
- A parameter `[auto ok: P]` asks the caller for a proof of `P`, found automatically from the facts in scope, or by deciding `P` when its values are known. An equation whose two sides are the same term, or compute to the same term, is proved even when its values are not known (`C (blank t) = C (blank t)`), and so is `p ↔ p` for any proposition `p`. `p ∨ q` is proved from either side: `[auto known: n = 80 ∨ n = 443]` is found under `if n == 443 then …`.

<!-- snippet: proofs.sw#decide -->
```stitchwort
def firstOr (fallback: Nat) (xs: List Nat): Nat := if nonempty: 0 < xs.length then xs.headOr fallback else fallback

def safeAt (v: Vec Nat 3) (i: Nat): Option Nat := if inRange: i < 3 then Some (v.getLt i) else None
```

`Vec.getLt` takes `[auto ok: i < n]`, so it can't be called out of range. Inside the `then` branch of `if inRange: i < 3`, the fact is in scope and `auto` finds it.

When you ask for a condition of your own that takes more than a comparison, give it a name: with `def Decimal.holds (scale: Nat) (value: Rat): Bool` and `[auto exact: Decimal.holds scale value = True]`, the error is "`Decimal.holds 2 12.505` is false", not the arithmetic inside it.

Where a proof is written out rather than asked for by a parameter (a lemma's premise that is an ordinary parameter, or a record's proof field), the term `auto` (`import Std (auto)`) stands for whatever an `[auto]` parameter would be given: a fact in scope, a check that can be run, or a short step from the facts: a side of an `∧` fact (`h: 0 < a ∧ 0 < b` gives `0 < b`), a goal `P ∧ Q` from `P` and `Q` found separately, an equation of pairs or records (`(xs.head, ys.head) = (Some a, Some b)`) from their parts' equations, or `d ≠ 0` from `0 < d`, `1 ≤ d`, `2 ≤ d`, …. It does no other arithmetic unless the module uses `arithmetic`, or has a range beside its `auto`s: `0 < n` from `2 ≤ n` is `E-AUTO-STUCK`, and you write `arithmetic` there (the full list is in `docs/syntax.md`, "`auto`, the term"). `(auto: used + 1 < capacity)` says which fact is meant. When nothing is found, the error is the `[auto]` parameter's (`E-AUTO-FALSE`, `E-AUTO-STUCK`, `E-AUTO-NONE`). `byDecision` is the same definition, for a closed statement.

<!-- snippet: proofs.sw#auto-term -->
```stitchwort
def spaceLeft (used capacity: Nat) (room: used < capacity): Nat := capacity - used

def spaceAfterOne (used capacity: Nat) (room: used + 1 < capacity): Nat := spaceLeft (used + 1) capacity auto
```

For a statement with no variables, the same term has a second name, `byDecision` (`import Std (byDecision)`): it runs the statement's check, for a comparison, a membership, or these joined by `∧`, `∨` and `¬`. `byComputing` isn't the tool there unless the statement is an equation, and the error says which is:

<!-- snippet: errors/by-computing-proposition.sw -->
```stitchwort
type Shift = { start: Nat, finish: Nat, ok: start < finish ∧ finish ≤ 1440 }

def day: Shift := { start = 480, finish = 1080, ok = byComputing }
```

<!-- output: check errors/by-computing-proposition.sw -->
```text
[E-TYPE-MISMATCH] Error: type mismatch
   ╭─[ errors/by-computing-proposition.sw:3:54 ]
   │
 3 │ def day: Shift := { start = 480, finish = 1080, ok = byComputing }
   │                                                      ─────┬─────
   │                                                           ╰─────── `byComputing` proves an equation or `Unit`, but the expected type is `480 < 1080 ∧ 1080 ≤ 1440`
   │
   │ Note 1: this statement has no variables, so if its kind can be checked by running it (a comparison, a membership, `∧`, `∨`, `¬`), it is proved by `byDecision` (`import Std (byDecision)`)
   │
   │ Note 2: or leave `ok` out: a proof field left out of a record is found the same way
   │
   │ Note 3: each part is proved by computing: `Both byComputing byComputing`
───╯
1 error: in `day`
```

A `Bool` can be stated too. Where a statement is expected (after the colon, in a parameter's type, in `if h: …`, or beside `∧`, `∨`, `¬`, `→` and `↔`), a `Bool` `b` means `b = True`, the statement that it computes to `True`. `∧`, `∨` and `¬` there are always the statement operators, each `Bool` beside them read on its own: `isSmall m ∧ isSmall n` is `isSmall m = True ∧ isSmall n = True`.

<!-- snippet: proofs.sw#bool-statement -->
```stitchwort
def isSmall (n: Nat): Bool := n <= 3

theorem smallBoth ∀ (m n: Nat) (h: isSmall m ∧ isSmall n): isSmall n := h.right

theorem smallSame ∀ (n: Nat) (h: isSmall n): isSmall n = True := h
```

The two ways of writing it are the same statement, so `smallSame` is proved by `h` itself, and goals show `isSmall n = True` as `isSmall n`. The one place to write `= True` out is a fact about the `Bool` `a && b` itself, as a program's `if` hands it over: `(a && b) = True`, which goals show that way too, since `a && b` alone would mean `a ∧ b`. A side of `=` is never read as a statement, so `(a == b) = c` still compares `Bool`s.

A fact about a test can also be used as the statement the test stands for, which [Tests and propositions](#tests-and-propositions) below explains.

To use a condition in a proof, `match` on it. `match fits: e with` splits on the value of `e`, replaces `e` with that value in the goal, and names the equation `fits`:

<!-- snippet: proofs.sw#match-equation -->
```stitchwort
def clampTo (limit n: Nat): Nat := if n ≤ limit then n else limit

theorem clampToAtMost ∀ (limit n: Nat): clampTo limit n ≤ limit := match fits: Nat.leq n limit with
  | True => fits
  | False => Nat.leRefl limit
```

`a <= b` used as a `Bool` is `Nat.leq a b`, so matching on `Nat.leq n limit` finds the `if`'s condition, and in each branch the `if` computes. With `?` in both branches, the goals show what's left:

<!-- snippet: errors/split-goals.sw@clampToAtMost -->
```stitchwort
theorem clampToAtMost ∀ (limit n: Nat): clampTo limit n ≤ limit := match fits: Nat.leq n limit with
  | True => ?
  | False => ?
```

<!-- output: check --strict errors/split-goals.sw -->
```text
[GOAL] Goal: in `clampToAtMost`
   ╭─[ errors/split-goals.sw:6:13 ]
   │
 6 │   | True => ?
   │             ┬
   │             ╰── limit: Nat
   │                 n: Nat
   │                 fits: n ≤ limit
   │                 ⊢ n ≤ limit
───╯
[GOAL] Goal: in `clampToAtMost`
   ╭─[ errors/split-goals.sw:7:14 ]
   │
 7 │   | False => ?
   │              ┬
   │              ╰── limit: Nat
   │                  n: Nat
   │                  fits: (n ≤ limit) = False
   │                  ⊢ limit ≤ limit
───╯
2 goals open
```

On `Nat`, the statement `a <= b` computes to `Nat.leq a b = True`, shown as `a ≤ b`, and the `Bool` `Nat.leq a b` alone as `a <= b`. Each goal is the statement with the branch's value put in, so the `if` is at the branch it takes: `n` where `fits` holds, `limit` where it doesn't. In the `True` branch the goal is exactly `fits`, and in the `False` branch it is `limit ≤ limit`, which `Nat.leRefl limit` proves.

The `match` looks for `e` in the goal as you wrote it first, so where it finds every occurrence there, the branches keep the goal's calls: matching on `flag` in `(if flag then double a else 0) = …` leaves `double a = …` in the `True` branch, not `a + a = …`. Here the condition is only inside `clampTo`, so it is found in what `clampTo limit n` computes to, and the branches show that.

The `match` replaces `e` in the goal and in the hypotheses, but not in a lemma you call inside a branch: `clampToAtMost limit n` still says `clampTo limit n ≤ limit`, where the `True` branch's goal has `n ≤ limit`. Since they differ only in `e` against its value, the lemma's proof is rewritten along `fits` for you:

<!-- snippet: proofs.sw#match-lemma -->
```stitchwort
theorem clampToFits ∀ (limit n: Nat): clampTo limit n ≤ limit ∧ clampTo limit n ≤ n := match fits: Nat.leq n limit with
  | True => Both (clampToAtMost limit n) (Nat.leRefl n)
  | False => Both (clampToAtMost limit n) arithmetic
```

The lemma's type is searched for `e` as the goal is, so it fits even where it writes `e` differently, up to computation (`xs.map (y => f a y)` for `xs.map (f a)`). It works without the name too: a `match` without one gets the equation, hidden, when a branch needs it. If the expression isn't in the goal at all, every arm gets the goal unchanged, and when an arm then fails the compiler warns (`W-MATCH-NOT-FOUND`), showing the goal as written: write the expression as the goal shows it, or bind it with a `let` first. The same goes the other way: a lemma's premise `Nat.leq n limit = True`, written in the `True` branch, is proved by `fits`, which says exactly that, and by `byComputing`, which rewrites `e` along the equation when computing alone doesn't prove a goal that still has it. That also covers a copy of `e` that appears only once the branch's value is put in and the goal computes further:

<!-- snippet: proofs.sw#match-uncovered -->
```stitchwort
def spare (n: Nat): Bool := 10 < n
def drop (n: Nat): Option Nat := if spare n then None else Some n
def kept (x: Option Nat): Bool := match x with
  | Some n => not (spare n)
  | None => True

theorem keptAfter ∀ (n: Nat): kept (drop n) = True := match spare n with
  | True => byComputing
  | False => byComputing
```

In the `False` branch the goal is `kept (if False then None else Some n) = True`, which computes to `not (spare n) = True`: the second `spare n` was inside `kept`, out of reach until `drop n` computed. `byComputing` replaces it with `False` and tries again.

To split on an `if`, match on its condition. Matching on the comparison's decision (`match Nat.decLessThan n limit with | { holds = True, sound = s, complete = _ } => … | { holds = False, … } => …`) refines the `if` as well, and also gives you evidence: `s byComputing` proves `n < limit` in the first arm (`examples/accept/match-decision-refines-if.sw`).

To follow a program's `if seen: xs.contains x = True`, match on the `Bool` test itself, naming it, rather than writing an `if` of the proof's own: a proof's `if` decides the proposition afresh, so the program's `if` does not compute in its branches, while matching on `xs.contains x` puts `True` or `False` in the goal for the program's own test to compute:

<!-- snippet: proofs.sw#match-if -->
```stitchwort
def step (xs: List Nat) (x: Nat): Nat := if seen: xs.contains x = True then 0 else 1

theorem stepLeOne ∀ (xs: List Nat) (x: Nat): step xs x ≤ 1 := match c: xs.contains x with
  | True => byComputing
  | False => byComputing
```

Matching on a decision's test, `match e: d.holds with`, works even where the goal or a hypothesis uses `d.sound x` or `d.complete h`, whose types mention `d.holds`: the match carries those proofs along `e`, so each arm still sees `d.sound x` (`examples/accept/match-decision-test-sound-hypotheses.sw`).

The same goes for a proof written in the goal whose type is about what you match on. In `Some ((f n).get (h n)) = f n`, with `h: ∀ (k: Nat) => f k ≠ None`, `match returned: f n with` takes `h n` out as a proof about the pattern, so the `Some v` arm's goal computes and the `None` arm can still use `h n returned`. You don't have to restate a lemma with the proof as a parameter to match on it. This is for proofs only: data in such a place (a `Tagged 2` where the goal would need a `Tagged x`) is still `E-MATCH-MOTIVE`, and the message names it (`examples/accept/match-motive-proof-term.sw`, `examples/reject/match-motive-data-term.sw`). `rewrite` does the same: with `e: f n = Some m`, `rewrite e` proves that goal, carrying `h n` along `e` to a proof of `Some m ≠ None` (`examples/accept/rewrite-proof-term.sw`).

A record with a proof field is built under such an `if`: `if ok: low ≤ high then Some { low, high, ok } else None`. To show that a value is read back, use `cases`, or `rewrite ok` with the proof you have: either goes to the branch, which keeps a proof of its own test, and any two proofs of a proposition are equal:

<!-- snippet: proofs.sw#read-back -->
```stitchwort
type Span = { low: Nat, high: Nat, ok: low ≤ high }

def Span.read (low high: Nat): Option Span := if ok: low ≤ high then Some { low, high, ok } else None

theorem Span.readBack ∀ (span: Span): Span.read span.low span.high = Some span := cases

theorem Span.readValid ∀ (low high: Nat) (ok: low ≤ high): Span.read low high = Some { low, high, ok } := rewrite ok
```

A goal after that step shows the branch. The proof it holds is one the compiler made from the test's, written `…`; after `rewrite ok then ?` on `Span.read low high = None` the goal is `Some { low = low, high = high, ok = … } = None`.

When the `if` is in the body of a `decreasing` function, `rewrite f.unfold` followed by a `match` on the condition splits it the same way (`examples/accept/match-if-decision-getlt.sw`). `match induct (f args)` often says more. It splits the goal along the function's own cases, one for each way through its `if`s (`eqIfTrue`, `eqIfFalseIfTrue`, …), and each case is given the condition's proof or refutation as a hypothesis, then the induction hypotheses:

<!-- snippet: proofs.sw#induct-if -->
```stitchwort
def entryAt (xs: List Nat) (position: Nat): Nat
    decreasing position
:=
  if inside: position < xs.length then xs.getLt position
  else if position = 0 then 0
  else entryAt xs (position - 1)

theorem entryAtInside ∀ (xs: List Nat) (position: Nat)
    (inside: position < xs.length):
    Some (entryAt xs position) = xs.get position :=
  match induct (entryAt xs position) with
    | eqIfTrue index fits => (List.getLtGet xs index fits).flipped
    | eqIfFalseIfTrue _ fits _ => Void.impossible (fits inside)
    | eqIfFalseIfFalse _ fits _ _ => Void.impossible (fits inside)
```

A `match` on such a condition that gives data rather than a proof is still `E-MATCH-MOTIVE`, whose note names the function's cases (`examples/reject/match-if-decision-getlt.sw`).

## How many calls: `f.time`

Every pure function `f` has a time function, `f.time`: it takes `f`'s arguments and gives the number of calls `f` makes on them, its own included. Constructors, matching and `let` are free; each call of a function, `+` included, counts one. An `Array` operation costs what the runtime's native for it does: `array.getOr i x` and `array.size` cost 1 wherever `i` is, and a change such as `array.set i x` costs 1 where it is the array's last use (nothing uses the old array afterwards) and a copy of the array, `array.size + 1`, where something still does. So a claim like "linear in the length" is a theorem you can prove, by the same induction as any other:

<!-- snippet: proofs.sw#time -->
```stitchwort
def countdown: Nat → List Nat
  | 0 => []
  | Succ k => [Succ k, ..countdown k]

theorem countdownTime ∀ (n: Nat): countdown.time n = n + 1 := match n with
  | 0 => byComputing
  | Succ k => arithmetic [countdownTime k]
```

It counts calls, not seconds. A function that takes a function gets one more argument for each, saying what a call of it costs, since that depends on what the caller passes:

<!-- snippet: proofs.sw#time-higher-order -->
```stitchwort
def applyTwice (f: Nat → Nat) (n: Nat): Nat := f (f n)

theorem applyTwiceTime ∀ (f fTime: Nat → Nat) (n: Nat): applyTwice.time f n fTime = fTime n + fTime (f n) + 1 :=
  byComputing
```

So std's `List.mapTimeIs` says `List.map.time xs f fTime = xs.sumBy fTime + xs.length + 1`. A definition whose body is a function (`def solve: (program: Program) → Nat := part1 ∘ furthestFirst`) has a time function on that function's arguments too, `solve.time program`. Naming the argument in the type, as here, lets a bound's `where` mention it. Naming `f.time` for a function that performs abilities that may resume (`{IO}`, not `{Fail}`), or returns a function that takes a function, is an error that says why.

A local `def` has a time function too, named as the definition is from outside: `weighted.go.time` takes the outer variables `go` uses (here `weight`), then its own parameters, and the owner's time is stated with it:

<!-- snippet: proofs.sw#time-local -->
```stitchwort
def weighted (weight: Nat) (xs: List Nat): Nat :=
  def go (total: Nat): (rest: List Nat) → Nat
    | [] => total
    | [x, ..rest] => go (total + x * weight) rest
  go 0 xs

theorem goTime ∀ (weight total: Nat) (rest: List Nat): weighted.go.time weight total rest = 3 * rest.length + 1 :=
  match rest with
    | [] => byComputing
    | [x, ..rest] => arithmetic [goTime weight (total + x * weight) rest]

theorem weightedTime ∀ (weight: Nat) (xs: List Nat): weighted.time weight xs = 3 * xs.length + 2 :=
  arithmetic [goTime weight 0 xs]
```

An exact count is a fragile promise: change how `sumAll` adds up and every caller's proof breaks. A public bound hides the constants, as `O(…)` does on paper. `t ∈ O (g)` says that `t` is at most a constant times `g + 1` on every input (some `c` and `d` make `t ≤ c * g + d` for every argument), with the sizes in `g` named after `where`:

<!-- snippet: proofs.sw#time-bound -->
```stitchwort
def sumAll: (xs: List Nat) → Nat
  | [] => 0
  | [x, ..rest] => x + sumAll rest

theorem sumAllTime ∀ (xs: List Nat): sumAll.time xs = 2 * xs.length + 1 := match xs with
  | [] => byComputing
  | [x, ..rest] => arithmetic [sumAllTime rest]

theorem sumAllLinear: sumAll.time ∈ O (n) where n := xs.length := Cost.ofLe _ _ 2 1 (xs => arithmetic [sumAllTime xs])
```

`O` is std's `Cost.O` (`import Std (Cost)`, `import Std.Cost (O)`), and `Cost.ofLe` proves one from explicit constants; `Cost.trans`, `Cost.add` and the other `Cost` lemmas combine bounds without them. Products and loops show the hidden `+ 1`: `Cost.mul` puts a product of an `O (f)` and an `O (g)` in `O ((f + 1) * (g + 1))`. Hover on `sumAll` shows the bound as `time O(n), n = xs.length, proved`.

A function that takes an interface, such as an `Ord` on its keys, is bounded for every instance at once. Its time function takes the cost of each method it calls as a parameter (`compareTime` for `compare`), so a bound has to say what a call costs: `compare costs ≤ c` after `where`, "each comparison costs at most `c`":

<!-- snippet: proofs.sw#time-bound-auto -->
```stitchwort
def distinct [auto ord: Ord k] (xs: List k): Nat := xs.toSet.size

theorem distinctTime ∀ [auto ord: Ord k] (xs: List k) (compareTime: k → k → Nat):
    distinct.time xs compareTime ≤ Set.fromList.time xs compareTime + 9 :=
  arithmetic

theorem distinctBound ∀ (c: Nat): distinct.time ∈ O (n * Nat.log2 n) where n := xs.length, compare costs ≤ c :=
  compareTime cheap =>
    Cost.mono _ _ _ (Cost.add _ _ _ (Set.fromListTimeBound c compareTime cheap) (Cost.const _ 9)) (xs =>
      distinctTime xs compareTime)

theorem distinctNatBound: Cost.O ((xs: List Nat) => xs.length * Nat.log2 xs.length) (xs =>
      distinct.time xs Nat.compare.time) :=
  distinctBound 3 Nat.compare.time Nat.compareTimeAtMost
```

`distinctBound` reads: for any key type with an order whose comparison costs at most `c`, counting the distinct items of `n` is O(n log n). The statement takes the comparison's cost and the fact that it is at most `c`, so the proof starts `compareTime cheap =>`. It is built from std's bound on `Set.fromList`, stated the same way, plus a constant. `distinctNatBound` uses it at one key type, with `Nat`'s own comparison and the lemma that it costs at most 3. The same works for a function argument, `List.map.time ∈ O (n) where n := xs.length, f costs ≤ k`. The constants behind the `O` are chosen once `c` or `k` is known, so they may grow with it, which `O (n)` doesn't show: a map whose function costs `k` takes `(k + 1) * n + 1`. State that count itself where the growth matters. A bound that leaves the cost out is claimed for a comparison of any cost, which can't be proved; the checker warns (`W-COST-UNBOUNDED`). Hover on `distinct` shows `time O(n * n.log2), n = xs.length, when compare costs ≤ c, proved`. The details are in [the syntax reference](../syntax.md#time-functions).

At a key type of your own, the comparison's cost has a name too: `Ord.compare.cost`, what one `compare` costs at that type's instance, whether the order is derived, std's, or declared by hand. A record with a derived order compares its fields in turn, so its cost is bounded from the fields' bounds, and std's lemma about a set lookup takes it from there:

<!-- snippet: proofs.sw#method-cost -->
```stitchwort
type Spot = { x: Int, y: Int }

theorem Spot.compareCostAtMost ∀ (a b: Spot): Ord.compare.cost a b ≤ 11 :=
  arithmetic [
    Int.compareTimeAtMost a.x b.x,
    Int.compareTimeAtMost a.y b.y,
    Std.Ordering.andThenTimeIs (a.x.compare b.x) (a.y.compare b.y)
  ]

theorem Spot.lookupAtMost ∀ (spots: Set Spot) (at: Spot):
    Set.contains.time spots at Ord.compare.cost ≤ (3 * Nat.log2 (spots.size + 1) + 3) * 13 + 7 :=
  Set.containsTimeAtMost spots at _ 11 (other => Spot.compareCostAtMost at other)
```

`Ord.compare.cost` is the very cost a definition's time function passes where it looks a `Spot` up, so `Spot.lookupAtMost` applies to it as it stands. If `Spot` gains a field, the first lemma is the one that fails, and its goal shows the new field's comparison. The same spelling works for any interface's method (`M.cost`), at any instance that is known; inside `∀ [auto ord: Ord k]` the cost is a parameter instead, as in `distinctTime` above.

## Tests and propositions

A program asks yes-or-no questions with a `Bool`: `booking.seats <= capacity`, `xs.all p`, `a == b`. A proof says the same things as statements: `booking.seats ≤ capacity`, `∀ x ∈ xs, p x`, `a = b`. This section is about moving between the two. Here is a record with a test on it:

<!-- snippet: tests-and-propositions.sw#booking -->
```stitchwort
type Booking = { name: Text, seats: Nat, wheelchair: Bool }

def Booking.fits (booking: Booking) (capacity: Nat): Bool := 0 < booking.seats && booking.seats <= capacity

def ada: Booking := { name = "Ada", seats = 2, wheelchair = False }
def bo: Booking := { name = "Bo", seats = 5, wheelchair = False }

test "a booking that fits" := ada.fits 4
test "one that doesn't" := !bo.fits 4
```

Write a `Bool` when the program has to run the question: in an `if`, a `filter`, a `test`. Write a statement when you want to prove something: a theorem's type, or the `∧`, `∨` and `¬` of a hypothesis. They share their symbols (`<=` and `≤`, `&&` and `∧`, `==` and `=`), and where a statement is expected a `Bool` is read as "it computes to `True`", as the previous section showed. So a theorem can take `booking.fits capacity` as a hypothesis: it says that the test came out `True`, and the rest of this section is about getting at what that tells you.

In a theorem's statement the same reading catches `False` and `True`: they are `Bool`s, so a theorem that concludes `False` states `False = True`, which says nothing about the hypotheses contradicting each other. The empty proposition is `Void` and the trivially true one is `Unit`; the hint `L-BOOL-FALSE-PROP` points at a `False` or `True` written in a statement. `()` proves `Unit`, and so does `byComputing`, also where the goal only computes to `Unit` (an arm of a definition returning a `Prop`), so one closer finishes the arms whether they leave an equation or `Unit`.

### A proposition as a test

A comparison is a statement until something asks for a `Bool`, so `let needsOne := booking => booking.wheelchair = True`, with nothing asking, is a function returning a statement. Where a function returning a `Bool` is wanted, as `filter` and `count` want, such a function is used as the test that decides it at each argument, as long as the statement can be decided: `bookings.count needsOne` is `bookings.count (booking => needsOne booking)`. The same goes for a definition that is a statement:

<!-- snippet: tests-and-propositions.sw#predicate -->
```stitchwort
def Booking.IsGroup (booking: Booking): Prop := booking.seats ≥ 4

def groups (bookings: List Booking): List Booking := bookings.filter Booking.IsGroup

def wheelchairs (bookings: List Booking): Nat :=
  let needsOne := booking => booking.wheelchair = True
  bookings.count needsOne

test "groups" := (groups [ada, bo]).map .name == ["Bo"]
test "wheelchairs" := wheelchairs [ada, bo] == 0

theorem groupKept ∀ (bookings: List Booking) (booking: Booking)
    (member: booking ∈ bookings) (big: booking.IsGroup):
    booking ∈ groups bookings :=
  List.memFilterIntro bookings Booking.IsGroup member big
```

`Booking.IsGroup` stays a statement, so the proof uses the one name both ways: as the test `filter` ran, and for the hypothesis `big`. A statement that is an `if` whose branch uses the condition's proof, `if i < xs.length then xs.getLt i = 0 else False` (`getLt` needs `i < xs.length`), is decided too: the condition first, then the branch it picks, with the proof in hand. A statement with no way to decide it, such as an `exists` over all numbers, can't be used as a test: the error says so, and the answer is to write the test as a function returning `Bool`.

A function whose statement is a `match` works too: each arm is decided on its own, so the test takes the arm the argument picks and decides that arm's statement.

<!-- snippet: tests-and-propositions.sw#predicate-match -->
```stitchwort
def tight (pairs: List (Nat, Nat)): Option (Nat, Nat) :=
  let snug := match | (seats, capacity) => seats ≤ capacity ∧ capacity ≤ seats + 1
  pairs.find snug

test "tight" := tight [(2, 6), (4, 5)] == Some (4, 5)
```

If one arm can't be decided, the error names that arm's statement.

### Taking a fact apart

`booking.fits capacity` is true only if both of its parts are. A pattern takes the fact apart as it would a statement `0 < booking.seats ∧ booking.seats ≤ capacity`, using `Both`, and a part can be picked out with `.left` and `.right`:

<!-- snippet: tests-and-propositions.sw#pieces -->
```stitchwort
theorem fitsSeats ∀ (booking: Booking) (capacity: Nat) (h: booking.fits capacity): booking.seats <= capacity :=
  match h with | Both _ small => small

theorem fitsPositive ∀ (booking: Booking) (capacity: Nat) (h: booking.fits capacity): 0 < booking.seats := h.left
```

Each pattern takes one layer. If the test were `a && b && c`, `Both _ rest` would leave `rest` as the fact `(b && c) = True`, and a pattern on `rest` takes that apart in turn. A test that failed is taken apart too, and what it says is what you would expect: `a && b` being `False` means one of them is, so the patterns are `Inl` and `Inr`:

<!-- snippet: tests-and-propositions.sw#negative -->
```stitchwort
theorem emptyOrTooBig ∀ (booking: Booking) (capacity: Nat)
    (h: booking.fits capacity = False):
    booking.seats = 0 ∨ capacity < booking.seats :=
  match h with
    | Inl zero => Inl arithmetic
    | Inr big => Inr big.read
```

The compiler can do this because every test has a **reading**: the statement it stands for. `&&`, `||` and `not` have theirs, and so do the library's tests (`xs.contains x` reads as `x ∈ xs`, `xs.all p` as "every member passes `p`", `xs.isEmpty` as `xs = []`, and `<=` as `≤`). `Booking.fits` has none of its own: the compiler looks at what it is defined as, `0 < booking.seats && booking.seats <= capacity`, and reads that. It follows definitions like this a few steps, and stops at an `opaque` one.

### `.read`

To use the whole fact as its proposition, write `.read`:

<!-- snippet: tests-and-propositions.sw#read -->
```stitchwort
theorem fitsBoth ∀ (booking: Booking) (capacity: Nat) (h: booking.fits capacity):
    0 < booking.seats ∧ booking.seats ≤ capacity :=
  h.read
```

Nothing converts a fact into its proposition silently, so where one is wanted and a test fact is given, the compiler says what it reads as and to add `.read`:

<!-- snippet: errors/fact-as-statement.sw -->
```stitchwort
import Std (Bool, Nat)

def isSmall (n: Nat): Bool := n <= 3

theorem bigWhenNot ∀ (n: Nat) (h: isSmall n = False): 3 < n := h
```

<!-- output: check errors/fact-as-statement.sw -->
```text
[E-TYPE-MISMATCH] Error: type mismatch
   ╭─[ errors/fact-as-statement.sw:5:64 ]
   │
 5 │ theorem bigWhenNot ∀ (n: Nat) (h: isSmall n = False): 3 < n := h
   │                                                                ┬
   │                                                                ╰── expected `3 < n`, but this has type `isSmall n = False`
   │
   │ Note: this is the test fact `isSmall n = False`, which reads as `3 < n`: add `.read` to use it as that
───╯
1 error: in `bigWhenNot`
```

Here `h.read` is the answer. A fact about a longer chain of `&&` is taken apart in one go with a tuple pattern: `let (a, b, c) := h.read` gives the first part, then the others as facts of their own, each usable as its proposition with `.read`. Equality works the same way. For a record with `==`, a fact `(a == b) = True` reads as `a = b`, the equation of the two records, not a list of what each field says, so it can be handed to `rewrite`:

<!-- snippet: tests-and-propositions.sw#same -->
```stitchwort
theorem sameName ∀ (a b: Booking) (h: a == b): a.name = b.name := rewrite h.read
```

### Building a fact

A fact can be built the way its statement is, from `Both`, `Inl`, `Inr`, `Witness` or a record:

<!-- snippet: tests-and-propositions.sw#build -->
```stitchwort
theorem fitsFrom ∀ (booking: Booking) (capacity: Nat)
    (positive: 0 < booking.seats)
    (small: booking.seats ≤ capacity):
    booking.fits capacity :=
  Both positive small

theorem fitsOrBigger ∀ (booking: Booking) (capacity: Nat) (h: booking.fits capacity): booking.fits (capacity + 1) :=
  Both h.left arithmetic
```

So a lemma can be stated about the test, which is what programs hand you, and proved from the statements you already have.

Where the reading is a `∧`, a tuple builds it as it takes it apart: `(positive, small)` for `fitsFrom`, and for a longer test `a && b && c`, `(ha, hb, hc)`, which is `Both ha (Both hb hc)`.

A proof of the whole reading builds the fact too, with no constructor: where a test fact is expected, the compiler accepts a proof of what it reads as, and a function where the reading is a "for all", a `≠` or a `¬`:

<!-- snippet: tests-and-propositions.sw#build-from-proof -->
```stitchwort
theorem noRoomLeft ∀ (booking: Booking) (capacity: Nat)
    (small: booking.seats < capacity):
    (capacity <= booking.seats) = False :=
  small

theorem allFit ∀ (bookings: List Booking) (capacity: Nat) (each: ∀ (b: Booking) => b ∈ bookings → b.fits capacity):
    bookings.all (b => b.fits capacity) :=
  b m => each b m

theorem booked ∀ (bookings: List Booking) (b: Booking) (m: b ∈ bookings): bookings.contains b := m
```

`(capacity <= booking.seats) = False` reads as `booking.seats < capacity`, so `small` is accepted, and hovering over it says which fact it builds. The compiler goes through the readings a layer at a time: `((a != b): Bool) = True` reads as `(a == b) = False`, which reads as `a ≠ b`, so a proof of `a ≠ b` builds it. A fact `e = False` whose test has no reading of its own is also built from `¬(e = True)`.

This happens only where the expected type is a test fact and the term doesn't fit it as it is. Where an equation is wanted (`Eq.flipped`, a `rewrite` rule) or nothing is expected (a `let` without a type), a fact is used as the equation it is, and a proof of the reading stays a proof of the reading. A proof of a whole `∧` doesn't build a `&&` fact either: build it part by part with `Both`, as above. Building is implicit, reading isn't: `h.read` is never built back into a fact, since that would turn one test into another with the same reading without saying so.

### `auto` and `cases`

`auto` and `cases` look at the facts in scope as what they read as, taken apart in turn. A function that asks for a proof, with `[auto ok: …]`, finds it in `fits`:

<!-- snippet: tests-and-propositions.sw#auto -->
```stitchwort
def Booking.spare (booking: Booking) (capacity: Nat) [auto ok: booking.seats ≤ capacity]: Nat :=
  capacity - booking.seats

def spareFor (booking: Booking) (capacity: Nat) (h: booking.fits capacity): Nat := booking.spare capacity

theorem allSmall ∀ (bookings: List Booking) (capacity: Nat) (h: bookings.all (b => b.fits capacity)) (b: Booking)
    (m: b ∈ bookings):
    b.seats ≤ capacity :=
  (h.read b m).right
```

`bookings.all p` reads as "for every `b` in `bookings`, `p b`", so `h.read` is a function from a member and its proof of membership to the fact about it. `auto` applies one like that once, to a member it can see:

<!-- snippet: tests-and-propositions.sw#auto-all -->
```stitchwort
def below (x: Nat) [auto ok: x < 5]: Nat := x

def firstBelow (xs: List Nat) (y: Nat) (m: y ∈ xs) (h: xs.all (x => x < 5)): Nat := below y
```

Once the list is a `[x, ..xs]`, as a `match` on it leaves it, `all` and `any` are the one step they take, so they read as `∧` and `∨`: `only: [d, ..more].all p` has `only.left : p d` and `only.right : more.all p`, and `[d, ..more].any p` is taken apart with `Inl` and `Inr` (or built with them). A list the program names by a call, such as `image.edges`, is read as the quantifier above, and so is `[].all p`. A literal list, `[1, 2, 3].all p`, is a cons: a chain of `∧`s.

Three things you could write against the quantifier don't apply to a cons: `h.read x m` on `[d, ..more].all p` (it isn't a function: the error points at `.left` and `.right`), `Witness x found` on `[d, ..more].any p` (a `∨`: use `Inl` and `Inr`), and `[d, ..more].all p = False` as `Witness`: it reads as `p d = False ∨ more.all p = False`, and `[d, ..more].any p = False` as the `∧` of the two. Where you want the quantifier, `(List.allReads xs p).forward h` gives it. `auto` uses both readings: it applies the `∀` to a member in scope as well as the parts of the `∧`.

### Your own readings

A test of your own gets a reading when the statement it stands for has a shape of its own. You declare it next to the test, as a theorem marked `@[reading]` that says the test is the statement. This is the test `within` and its record `Within`:

<!-- snippet: proofs.sw#readings -->
```stitchwort
type Within (lo: Nat) (x: Nat) (hi: Nat): Prop = { low: lo ≤ x, high: x ≤ hi }

def within (lo x hi: Nat): Bool := lo <= x && x <= hi

@[reading]
theorem withinReads ∀ (lo x hi: Nat): within lo x hi ↔ Within lo x hi :=
  { forward = h => { low = h.left, high = h.right }, backward = r => Both r.low r.high }

theorem withinHigh ∀ (lo x hi: Nat) (h: within lo x hi): x ≤ hi := match h with | { low, high } => high

theorem withinLow ∀ (lo x hi: Nat) (h: within lo x hi): lo ≤ x := h.read.low

theorem withinSelf ∀ (x: Nat): within x x x := { low = Nat.leRefl x, high = Nat.leRefl x }

theorem eitherSide ∀ (a b: Bool) (h: (a || b) = True): b ∨ a := match h with
  | Inl ha => Inr ha
  | Inr hb => Inl hb
```

With it, a pattern, a record or `.read` on a fact about `within lo x hi` works as on `Within lo x hi`. A test has one reading for `= True` and one for `= False`, declared next to its function. A fact `e = False` for a test with no reading of its own reads as `¬e`, and where nothing reads (`h: flag = True` with `flag` a variable), `E-NO-READING` says what the test is and, for a pattern, what it reads as instead:

<!-- snippet: errors/no-reading.sw -->
```stitchwort
import Std (Bool, Nat)

theorem flagged ∀ (flag: Bool) (n: Nat) (h: flag = True): n = n := match h with | Both a b => byComputing
```

<!-- output: check errors/no-reading.sw -->
```text
[E-NO-READING] Error: this test fact can't be taken apart with `Both`
   ╭─[ errors/no-reading.sw:3:83 ]
   │
 3 │ theorem flagged ∀ (flag: Bool) (n: Nat) (h: flag = True): n = n := match h with | Both a b => byComputing
   │                                                                                   ────┬───
   │                                                                                       ╰───── `flag` has no reading, so it has no parts
   │
   │ Note: a test fact can always be matched by a name
───╯
1 error: in `flagged`
```

For a test that is `==`, no reading is needed: the fact reads as what the decision decides, `(a == b) = True` as `a = b` and `(a == b) = False` as `a ≠ b`. That holds whatever the type: one known only to have `DecEq`, and a list, a `Text`, a tuple, an `Option`, a `Char` (`(c == 'a') = True` reads as `c = 'a'`) or a type with a hand-written instance. It is the equation of the two sides as written, not the test the comparison computes to: `[x, ..xs] == [y, ..ys]` reads as `[x, ..xs] = [y, ..ys]`, not as a conjunction of its heads and its tails, so `Both` doesn't take it apart. A type that has readings of its own for its test (`Nat`, a derived `DecEq`) reads as they say, which is the same equation.

<!-- snippet: proofs.sw#readings-decisions -->
```stitchwort
theorem sameKey ∀ [auto eq: DecEq k] (a b c: k) (h: (a == b && b == c) = True): a = c := match h with
  | Both ab bc => rewrite ab.read, bc.read

theorem differ ∀ [auto eq: DecEq k] (a b: k) (h: (a == b) = False): a ≠ b := h.read
```

When you write a decision of a statement that some test reads as, write it with that test, `{ holds = isSmall n, … }`, so that `if Small n` and `if isSmall n` are the same computation; a decision that tests with another function gets the warning `W-DECISION-TEST`. The same check covers an equation `a = b` at a type whose equality test has a reading as `a = b`: write its decision with that test too.

### What isn't read yet

- **Goals.** `auto` and `cases` read the facts you hold, not the goal. A goal is proved as its own statement, by building it as above or by deciding it when its values are known.
- **A `&&` whose right side uses the left's proof**, as in `i < xs.length && xs.getLt i == x`, isn't a plain conjunction and has no reading.
- **Deep tests.** A test of a test, such as `(xs.filter p).contains k`, isn't taken as `k ∈ xs ∧ p k`: that is a rewrite, not a reading.
- **Tests that may perform effects.** A test that takes a callback with an effect, or whose result may perform one, has no reading; a reading is stated for pure tests.
- **A rule's conclusion.** When `auto` applies a "for all" it doesn't read the conclusion as well: with `xs.all (x => x != 0)` in scope and the goal `y ≠ 0`, write `h.read y m`, or state the hypothesis as `∀ (x: Nat) => x ∈ xs → x ≠ 0`.

## Membership, "if and only if", "there exists", "for all"

Three more forms come up in statements, each with a Unicode spelling you may use instead:

<!-- snippet: proofs.sw#logic -->
```stitchwort
theorem headIn ∀ (x: Nat) (rest: List Nat): x ∈ [x, ..rest] := Inl byComputing

theorem notInEmpty ∀ (x: Nat): x ∉ [] := none => none

theorem bothWays ∀ (p q: Prop): p ∧ q ↔ q ∧ p :=
  { forward = h => Both h.right h.left, backward = h => Both h.right h.left }

theorem hasSquareRoot: ∃ (n: Nat) => n * n = 49 := Witness 7 byComputing

def unseen (seen xs: List Nat): List Nat := xs.filter (x => x ∉ seen)
```

- `x in xs` (or `x ∈ xs`) says `x` is in the list `xs`; `x !in xs` (`x ∉ xs`) says it isn't. On a `NonEmptyList`, a `Set`, or the keys of a `Map`, it works the same way. As a condition, membership is decided like `<=`: `xs.filter (x => x !in seen)` keeps what hasn't been seen.
- `p <-> q` (`p ↔ q`) says each implies the other. A proof is a record of the two directions, `forward` and `backward`.
- `exists (n: Nat) => P` (`∃ (n: Nat) => P`) says some `n` makes `P` true. A proof is a `Witness`: the value, and a proof that it works.

The other Unicode spellings are `→ ∧ ∨ ¬ ≤ ≥ ≠` for `-> && || ! <= >= !=`. They mean exactly the same as the ASCII. Messages show a statement in the Unicode forms (`n ≤ limit`, `a ∧ b`) and a `Bool` computation in ASCII (`(n <= limit) = False`, `a && b`), whichever you wrote, so a message tells you which of the two you have. [The syntax reference](../syntax.md#logic-notation-in---and-exists) has the full list and the precedence table.

"For all" has a form of its own too:

<!-- snippet: proofs.sw#forall -->
```stitchwort
theorem zeroPlusAll ∀ (n: Nat): 0 + n = n := byComputing

theorem atOneAndTwo ∀ (p: Nat -> Prop) (all: ∀ (n: Nat) => p n): p 1 ∧ p 2 := Both (all 1) (all 2)

theorem swapSum ∀ (comm: ∀ (a b: Nat) => a + b = b + a): 2 + 5 = 5 + 2 := comm 2 5
```

`forall (n: Nat) => P` (`∀ (n: Nat) => P`) says `P` holds for every `n`. It's another way to write the function type `(n: Nat) -> P`, so a proof of it is a function from each `n` to a proof of `P`, and using one is a call: `all 1` is a proof of `p 1`. Several parameters go together, as in `∀ (a b: Nat) => …`, and like `exists` the statement runs to the end, so `∀ (n: Nat) => n > 0 -> P n` says `P n` for every positive `n`.

A quantifier is often about the elements of a collection, and can say so in its binder: `∀ (x ∈ xs) => P` is "for every `x` in `xs`, `P`", and `∃ (x ∈ xs) => P` is "some `x` in `xs` makes `P` true":

<!-- snippet: proofs.sw#bounded -->
```stitchwort
def Highest (adapters: List Nat) (highest: Nat): Prop := highest ∈ adapters ∧ (∀ (x ∈ adapters) => x ≤ highest)

theorem belowTop ∀ (n: Nat): ∀ (i ∈ 0 ..< n) => i < n := i inRange => arithmetic

theorem bigOne: ∃ (n ∈ [4, 9]) => n ≥ 5 := (9, Inr (Inl byComputing), arithmetic)

def CloseTogether (readings: List Nat): Prop := ∀ (low high ∈ readings) => low ≤ high → high - low ≤ 10
```

They are shorthand: `∀ (x ∈ xs) => P` is `∀ (x: _) => x ∈ xs → P`, and `∃ (x ∈ xs) => P` is `∃ (x: _) => x ∈ xs ∧ P`, the same statements with the same hashes. So a proof of the `∀` takes the element and then the proof that it is in the collection (`i inRange => …`), and a proof of the `∃` is a tuple of the element, its membership and the rest. The variable's type is the collection's element type; where nothing fixes it, write it inside: `∀ ((n: Int) ∈ [1, 2, 3]) => …`. The collection may be a list, a `NonEmptyList`, a range, a set, a map (its keys), a bag or a bimap (its keys), as for `x ∈ c`. Several binders nest left to right, so a later one can range over an earlier one, `∀ (row ∈ grid) (cell ∈ row) => cell < 10`, and several names before one `∈` are a binder each over the same collection: `(low high ∈ readings)` is `(low ∈ readings) (high ∈ readings)`, as `(a b: Nat)` is `(a: Nat) (b: Nat)`. `stitchwort fmt` writes adjacent binders over the same collection that way.

"Everything in `a` is in `b`" has its own symbol: `a ⊆ b` is `∀ (x ∈ a) => x ∈ b`, the same statement again, and `a ⊇ b` is `b ⊆ a`. So a proof of one is a function of a member and its membership, and a hypothesis `sub: a ⊆ b` is used by applying it, `sub x member`. As a condition it is a test, like `∈`:

<!-- snippet: proofs.sw#subset -->
```stitchwort
theorem stillAllowed ∀ (asked allowed more: List Nat) (sub: asked ⊆ allowed) (grows: allowed ⊆ more): asked ⊆ more :=
  x member => grows x (sub x member)

def refused (allowed: List Nat) (requests: List (List Nat)): List (List Nat) :=
  requests.filter (asked => ¬(asked ⊆ allowed))

test "refused" := refused [1, 2, 3] [[1], [2, 5], [3, 1]] == [[2, 5]]
```

Either side may be a list, a `Set`, the keys of a `Map` or a `Bag`, and the two needn't match: `xs ⊆ seen` asks whether every element of the list `xs` is in the set `seen`. These two symbols have no ASCII spelling; without them, write the `forall`, or the test `a.isSubset b` on sets.

`∪` and `∩` make sets in statements as they do in code (they are `Union` and `Intersect`, [chapter 5](05-interfaces.md)), and `Set` ships the lemmas that connect them to `⊆`: `Set.subsetUnionLeft`, `Set.subsetUnionRight`, `Set.intersectSubsetLeft`, `Set.unionSubset`, `Set.subsetIntersect` and `Set.subsetTrans`. A proof is a chain of them:

<!-- snippet: proofs.sw#setops -->
```stitchwort
theorem insideBoth ∀ (a b: Set Nat): a ∩ b ⊆ a ∪ b :=
  Set.subsetTrans (a ∩ b) a (a ∪ b) (Set.intersectSubsetLeft a b) (Set.subsetUnionLeft a b)

theorem unionGrows ∀ (a b c: Set Nat) (ab: a ⊆ b): a ∪ c ⊆ b ∪ c :=
  Set.unionSubset a c (b ∪ c) (Set.subsetTrans a b (b ∪ c) ab (Set.subsetUnionLeft b c)) (Set.subsetUnionRight b c)
```

Write `∀` for a hypothesis that is about every value, as `all` and `comm` are. A theorem's own variables go before the colon, either in brackets (`theorem zeroPlus (n: Nat): 0 + n = n`) or after `∀` (`theorem zeroPlusAll ∀ (n: Nat): 0 + n = n`); the two state the same thing. A `∀` after the colon gets the warning `L-THEOREM-BINDERS`, and the editor's quick fix moves its variables before the colon. Goals and messages show a function type whose result is plainly a statement with `∀`, however it was written ([the syntax reference](../syntax.md#logic-notation-in---and-exists) says when).

### Building and opening `∃` and `∧`: tuples

Where a proof of `∃` or `∧` is wanted, a tuple builds it, and as a pattern a tuple takes one apart. Tuples nest to the right, as `∃ (n: Nat) => A ∧ B` does, so one tuple has a part per binder and per `∧`, in the order the statement says them:

<!-- snippet: proofs.sw#tuples -->
```stitchwort
theorem squareRoot: ∃ (n: Nat) => n > 2 ∧ n * n = 49 := (7, byDecision, byComputing)

theorem rootOf ∀ (h: ∃ (n: Nat) => n > 2 ∧ n * n = 49): ∃ (m: Nat) => m * m = 49 :=
  let (n, _, square) := h
  (n, square)

theorem swapAnd ∀ (p q: Prop): p ∧ q → q ∧ p
  | (a, b) => (b, a)

theorem secondOf ∀ (p q: Prop) (h: p ∧ q): q := h.right
```

`(7, byDecision, byComputing)` is short for `Witness 7 (Both byDecision byComputing)`: the same proof, with the same hash, without the constructor names and their brackets. `let (n, _, square) := h` opens `h`, naming the witness and the fact wanted and skipping the other with `_`; on an `∃` a pattern `let` is the one-arm `match`, so it works wherever `match h with | (n, _, square) => …` would. On a proof of `∧` (or a record of proofs) it takes the parts out with `.left` and `.right` (or the fields) instead, which is quicker, leaving the goal as it was; if the rest of the proof needs the goal refined as a `match` would, it is that `match`. The same pattern goes in a `match` arm, a lambda's parameter (`(a, b) => …`), a clause lambda (`match | (a, b) => …`) and an arm, as in `swapAnd`. Where a tuple stops early, its last part stands for the rest of the chain: on `p ∧ q ∧ r`, `let (a, rest) := h` gives `rest: q ∧ r`.

A pattern that may not match takes an `else`, as in a program ([chapter 2](02-values-and-definitions.md#blocks)): `let Some x := o else p` is `match o with | Some x => … | _ => p`, so each side's goal is refined as that `match` refines it. Below the line `o` is `Some x`; in the `else` it is `None`, so `o = None` computes:

<!-- snippet: proofs.sw#let-else-proof -->
```stitchwort
theorem someOrNone ∀ (o: Option Nat): o = None ∨ (∃ (x: Nat) => o = Some x) :=
  let Some x := o else Inl byComputing
  Inr (x, byComputing)
```

To pick one part of a `∧`, `.left` and `.right` are shorter still, as in `secondOf`. For a part deep in a chain, a pattern `let` with `_` for the rest usually reads better than `h.right.right.left`.

A tuple of a value and a proof needs to know which `∃` it proves, since a witness and a proof fit many statements; use it where the goal is known, or give the type. A tuple whose first part is a proof is a `∧` even with nothing expected: `let both := (b, a)`. And too many parts is an error that counts them for you:

<!-- output: check errors/tuple-parts.sw -->
```text
[E-TUPLE-PARTS] Error: this gives 4 parts, but the goal takes 3
   ╭─[ errors/tuple-parts.sw:3:57 ]
   │
 3 │ theorem squareRoot: ∃ (n: Nat) => n > 2 ∧ n * n = 49 := (7, byDecision, byComputing, byComputing)
   │                                                         ────────────────────┬────────────────────
   │                                                                             ╰────────────────────── this proves `∃ (n: Nat) => 2 < n ∧ n * n = 49`
   │
   │ Note: a tuple proves a chain of `∃` and `∧` one part at a time, from the outside in:
   │         1. a value for `n`
   │         2. a proof of `2 < n`
   │         3. a proof of `n * n = 49`
───╯
1 error: in `squareRoot`
```

Pairs of data are unchanged: on data, `(a, b)` is a pair as before. For a proposition with many named parts used in several theorems, a record proposition (`{ seen, spelled, .. }`) says which part is which better than a position does; tuples don't build or open records.

## Types that mention values

A type can mention values: `Vec Nat 3` is a list of exactly three numbers, and `Fin 3` a number below 3. A function's type can then say more than its name does, and the checker holds callers to it:

<!-- snippet: proofs.sw#dependent -->
```stitchwort
def pick (v: Vec Nat 3): Nat := v.get 2

theorem pickTrio: pick [1, 2, 3] = 3 := byComputing
```

`v.get 2` needs a `Fin 3`; a `2` is accepted because it's below 3, and `v.get 3` would be an error. A proof is just the most extreme case of this: a type that mentions values, such as `x + 1 <= 10`, with no data in it. You'll find proofs inside ordinary types too, as fields: `type Dial (highest: Nat) = { position: Nat, inRange: position <= highest }` is a number that is known to be in range, everywhere it goes. Reading the field, `d.inRange`, gives that proof at its type as the record declares it, `d.position <= highest`: hovers and messages show a field's type as written, not what the definitions in it compute to. Building one, a literal may leave the proof field out where a fact in scope gives it, as `if position <= highest then Some { position } else None` does ([chapter 3](03-data.md#proof-fields)).

## A specification and its program

The useful theorems say that a program meets a **specification**: a definition that is obviously right, even if it's slow. Here the specification is the plain recursive sum, the program a loop with an accumulator, and the theorem says they agree on every input:

<!-- snippet: proofs.sw#spec -->
```stitchwort
-- The specification: the plain recursive sum.
def sumTo: Nat → Nat
  | 0 => 0
  | Succ k => Succ k + sumTo k

-- The program: a loop with an accumulator.
def sumFast (n: Nat): Nat :=
  def loop: Nat → Nat → Nat
    | 0, total => total
    | Succ k, total => loop k (total + Succ k)
  loop n 0

-- What the loop computes, for any accumulator: the general statement is
-- what makes the induction go through.
theorem loopIsSum ∀ (n total: Nat): sumFast.loop n total = total + sumTo n := match n, total with
  | Zero, total => byComputing
  | Succ k, total => arithmetic [loopIsSum k (total + Succ k)]

theorem sumFastIsSum ∀ (n: Nat): sumFast n = sumTo n := loopIsSum n 0
```

The proof shows a common move: the statement about `sumFast` alone isn't provable by induction, because `loop` is called with a changing accumulator. So the lemma `loopIsSum` states what `loop` computes for *every* accumulator, and the main theorem is the case `total = 0`. In the `Succ` case, `sumFast.loop (Succ k) total` computes to `sumFast.loop k (total + Succ k)`, the hypothesis says what that is, and `arithmetic` does the arithmetic.

Two habits help:

- **Prove the function callers use.** The theorem is about `sumFast`, the function the program exports, not just about its inner loop. A proof about a helper says nothing about a wrapper that calls it wrongly.
- **State the specification the way the problem does**, even if it's slow, and let the proof bridge the gap. If the specification is clever, it can be wrong in the same way as the program.

The same applies to exported functions ([chapter 11](11-running-and-shipping.md)), which are where a theorem is worth most:

<!-- snippet: proofs.sw#export -->
```stitchwort
export def clampPercent (n: Nat): Nat := clampTo 100 n

theorem clampPercentAtMost ∀ (n: Nat): clampPercent n ≤ 100 := clampToAtMost 100 n
```

## Hiding a definition: `opaque`

The checker looks inside definitions: `byComputing` computes through them, and so does every later proof, even when the body is long or only an implementation detail. An `opaque def` is checked and run like any other, but other declarations see only its name and type. A call is equal to another call only through its arguments:

<!-- snippet: errors/opaque.sw -->
```stitchwort
opaque def checksum (xs: List Nat): Nat := xs.foldLeft 0 (sum x => (sum * 31 + x) % 65521)

theorem checksumNil: checksum [] = 0 := byComputing
```

<!-- output: check errors/opaque.sw -->
```text
[E-REFL] Error: `byComputing` can't prove this
   ╭─[ errors/opaque.sw:3:41 ]
   │
 3 │ theorem checksumNil: checksum [] = 0 := byComputing
   │                                         ─────┬─────
   │                                              ╰─────── `checksum []` and `0` aren't equal
   │
   │ Note 1: `byComputing` proves `a = b` only when both sides compute to the same value
   │
   │ Note 2: `checksum` is opaque, so its body isn't used here
   │
   │ Note 3: add `unfolding checksum` after this declaration's signature, or rewrite with `checksum.unfold`
───╯
1 error: in `checksumNil`
```

A declaration that needs the body says so with `unfolding` after its type, or rewrites with the equation `checksum.unfold`:

<!-- snippet: proofs.sw#opaque -->
```stitchwort
opaque def checksum (xs: List Nat): Nat := xs.foldLeft 0 (sum x => (sum * 31 + x) % 65521)

theorem checksumNil: checksum [] = 0 unfolding checksum := byComputing

test "checksum" := checksum [1, 2] == 33
```

The program still runs the body, and the test uses it. What opacity changes is what other proofs can see: one that doesn't say `unfolding` can't depend on the body, and its check doesn't have to compute through it. `unfolding` is for a theorem or another `opaque def`, and not for a plain `def`, whose body is always visible.

Every theorem's proof is hidden in the same way, always, without being written `opaque`: a proof's body is **sealed**. Other declarations use what a theorem states, never how it was proved, so changing a proof can't break another one. A theorem can't be named in `unfolding` (`E-UNFOLDING-THEOREM`), and when a computation gets stuck on a theorem's proof (moving a value along an equation it proves, say), the error says the proof is sealed.

## Proofs about effectful code

A handler applied to a computation of a known shape computes, so many facts about effectful code are `byComputing` ([chapter 8](08-abilities.md)). A law about *any* computation needs to split on what the computation does. `match reify t with` does that, with clauses written as a handler's: one for finishing with a value, and one per operation:

<!-- snippet: proofs.sw#reify -->
```stitchwort
theorem orElseIsGetOrElse ∀ (fallback: a) (t: () → {Fail} a):
    Fail.orElse fallback t = (Fail.toOption t).getOrElse fallback :=
  match reify t with
    | return x => byComputing
    | Fail.stop message, _ => byComputing
```

In each clause, the computation in the goal is replaced by what it did, and both handlers compute. `reify` is only allowed in proofs: a program can run a computation or hand it to a handler, but can't look inside it.

The same split works on a call of your own helper, inside something larger. `visit` below runs `caller` under two handlers; the theorem doesn't look at how `caller` decides, only at what it did, which its row says is one of two things:

<!-- snippet: proofs.sw#reify-helper -->
```stitchwort
type Refusal = | NoToken | UnknownToken (token: Text)

def caller (token: Option Text): {Throw Refusal} Text :=
  let Some given := token else Throw.throw NoToken
  if given == "s3cret" then "ada" else Throw.throw (UnknownToken given)

--| Counts a visit by a known caller: the count afterwards, and the greeting
--| or the refusal.
def visit (count: Nat) (token: Option Text): (Nat, Result Text Refusal) := State.run count (() =>
  Throw.toResult (() =>
    let name := caller token
    State.modify (n => n + 1)
    "hello ${name}"))

theorem refusedVisitsDontCount ∀ (count: Nat) (token: Option Text) (refusal: Refusal)
    (refused: (visit count token).snd = Err refusal):
    (visit count token).fst = count :=
  match reify (() => caller token) with
    | return name => cases
    | Throw.raise thrown, _ => byComputing
```

Reach for this when `cases` on such a goal wanders into the helper's body: the helper stays as it is, and nothing is proved about it first. Every call of it in the goal and in the hypotheses, under whatever handlers, becomes what it did. For a helper that can only stop, the library says the same as an equation, `Throw.isItsResult` (and `Fail.isItsResult`): the call is its result, thrown again. A `rewrite` with it turns the call into a `Result` to split on:

<!-- snippet: proofs.sw#reify-law -->
```stitchwort
theorem visitsCountAtMostOne ∀ (count: Nat) (token: Option Text): (visit count token).fst ≤ count + 1 :=
  rewrite Throw.isItsResult (() => caller token) then
    match Throw.toResult (() => caller token) with
      | Ok name => arithmetic
      | Err refusal => arithmetic
```

`match reify` splits on the first thing a computation does. For a helper that can only throw or fail that is all it does. A helper that is answered and carries on (it reads the state, then decides) needs a law about its handler, as `State.runThen` is for `State.run`.

For a handler of your own, such a law says what one operation does to the rest of the program, `rest`, a function of what the operation answers. `byComputing` proves it, whether the clause calls `resume` itself or hands it to a loop, as `oneOf` does here to give an answer for each option:

<!-- snippet: proofs.sw#handler-law -->
```stitchwort
ability Choose where
  oneOf: List Nat → {Choose} Nat

def answers (prog: () → {Choose} a): List a :=
  handle prog() with
    | return answer => [answer]
    | oneOf options, resume => options.flatMap resume

theorem answersEach ∀ (options: List Nat) (rest: Nat → {Choose} a):
    answers (() => rest (Choose.oneOf options)) = options.flatMap (option => answers (() => rest option)) :=
  byComputing
```

With a loop there is a step that doesn't compute. The handled program, which has nothing left to perform, was moved to other abilities on one side and not on the other, and that isn't printed. The library's `Effect.translateNoOp` says that such a program is its result wherever it is moved, and `byComputing` uses it when that is where the two sides differ. In the middle of a longer proof, where the goal isn't closed yet, `rewrite Effect.translateNoOp` does the same step by itself.

The same laws take a longer function apart, a call at a time. `State.runThen first rest` says that running `first` and then `rest` is running `first`, and then `rest` from the state it left, with what it gave. Leave `rest` as `_`: it is all that the function does after the call, and is read off the goal, so the proof doesn't repeat the function's body.

<!-- snippet: proofs.sw#law-per-call -->
```stitchwort
--| Takes `wanted` from the stock, one box at a time: how many there were.
def take: (wanted: Nat) → {State Nat} Nat
  | 0 => 0
  | Succ wanted =>
    match State.get () with
      | 0 => 0
      | Succ left =>
        State.put left
        take wanted + 1

def order (first second: Nat): {State Nat} Nat :=
  let big := take first
  let small := take second
  big + small

theorem takeKeepsCount ∀ (stock wanted: Nat):
    (State.run stock (() => take wanted)).fst + (State.run stock (() => take wanted)).snd = stock :=
  match wanted, stock with
    | 0, _ => byComputing
    | Succ _, 0 => byComputing
    | Succ wanted, Succ left =>
      rewrite State.runThen (() => take wanted) (taken => taken + 1) left then arithmetic [takeKeepsCount left wanted]

theorem orderKeepsCount ∀ (stock first second: Nat):
    (State.run stock (() => order first second)).fst + (State.run stock (() => order first second)).snd = stock :=
  let big := takeKeepsCount stock first
  let small := takeKeepsCount (State.run stock (() => take first)).fst second
  rewrite State.runThen (() => take first) _ stock, State.runThen (() => take second) _ _ then arithmetic
```

Each `let` in `order` became a step of its own, and the facts proved about `take` are about those steps. A law you proved about your own handler, for any `first` and any `rest`, works the same way. If the handled program is too large for `rewrite`, join the laws instead, each with its `_`: `(law … _).trans ((law … _).trans (law … _))`. Each then finds its `_` in what the one before it gave. In a `calc` whose lines are `_` too, nothing says which function is meant.

## Walking effectful code: `byWalking`

A statement about a parser, such as `Parse.Gives inv (() => p x) post` ("whatever `p x` gives, `post` holds of it"), is proved by following the code: a lemma for each call it makes, a `match` wherever it decides something, and the statement's own post at each value it gives. `byWalking [lemmas] then t` writes that proof for you. It follows the code step by step and, at each call, uses the lemma you named in the brackets, the theorem being proved (at a recursive call), a hypothesis about a parameter, or the lemma registered for the function with `@[walk]`, in that order:

<!-- snippet: proofs.sw#walk -->
```stitchwort
def nextNumber(): {Parse Nat} Option Nat := Parse.next (n => True)

@[walk]
theorem givesNextNumber: Parse.Gives Parse.Invariant.any (() => nextNumber()) ((seen: Option Nat) => True) :=
  Parse.readsWeaken (Parse.readsNext (n => True)) (read value proved => byComputing)

def capped (limit: Nat): {Parse Nat} Nat := match nextNumber() with
  | Some n => if n <= limit then n else limit
  | None => 0

theorem givesCapped ∀ (limit: Nat): Parse.Gives Parse.Invariant.any (() => capped limit) (n => n <= limit) :=
  byWalking []
```

The walk splits where the program does (the `match` and the `if`, keeping the condition as a hypothesis), and closes what is left at each value by computing, a hypothesis, `arithmetic`, or the `t` after `then`. Its proof is an ordinary chain of the family's lemmas (`Parse.givesThen`, `Parse.givesDone`, `Parse.givesWeaken`), which the kernel checks as usual. `stitchwort check --expand-walk FILE` writes that chain into the file in place of the walk, and prints which lemma it used at each call; `--stdout` prints the chain instead, leaving the file unchanged, with the lemma trace on standard error. That is also the way to take over by hand where the leaves need different proofs.

The same step proves that two runs of a parser agree (`Parse.Follows same alike (() => p x) (() => p y)`): it walks both runs side by side, takes one lemma for each pair of calls, splits once where both runs split on the same value, and stops, showing both, where the two runs' code takes different shapes.

A function without a lemma is not looked into unless you ask: `byWalking [unfold helper]`. When the walk can't go on, `E-WALK` names the call, or the leaf, and shows the goal there. Details: [the syntax reference](../syntax.md#bywalking).

## What a printer writes reads back: `Parse.Runs`

A program that writes something down and reads it later wants a theorem saying that what it wrote reads as what it was. `Parse.Runs p read rest value` says that the parser `p`, on input that starts with `read` and goes on as `rest`, succeeds: it reads exactly `read` and gives `value`. Each piece of a parser has such a lemma (`Parse.runsChar`, `Parse.runsNat`, `Parse.runsNatText` for a number as `toText` writes it, `Parse.runsEnsure` for a check that holds, `Parse.runsSepBy1`, …), and `stitchwort search Parse.Runs` lists them. A parser that does one thing after another is proved by putting its pieces' lemmas in the same order:

<!-- snippet: proofs.sw#reads-back -->
```stitchwort
def pageRange(): {Parse Char} (Nat, Nat) :=
  let first := Parse.nat()
  Parse.char '-'
  let last := Parse.nat()
  (first, last)

def written (first last: Nat): List Char := first.toText.toList ++ ['-', ..last.toText.toList]

theorem pageRangeRuns ∀ (first last: Nat) (rest: List Char)
    (stops: rest.takeWhile Parse.isDigit = []):
    Parse.Runs pageRange (written first last) rest (first, last) :=
  rewrite List.appendAssoc first.toText.toList ['-', ..last.toText.toList] rest then
    Parse.runsOnThen
      (Parse.runsNatText first _ byComputing)
      (Parse.runsOnThen
        (Parse.runsChar '-' _)
        (Parse.runsOnMap (last => (first, last)) (Parse.runsNatText last rest stops)))

theorem pageRangeReadsBack ∀ (first last: Nat): Parse.run (written first last) pageRange = Ok (first, last) :=
  Parse.runsRun _ _ _ (pageRangeRuns first last [] byComputing)
```

`Parse.runsOnThen` takes the lemma for the next call, then the one for everything after it, and `Parse.runsOnMap` is for the value built at the end. Each lemma says what it needs of the input that follows: `nat` takes all the digits there are, so what comes after a number mustn't start with one. Here that is a `-` after the first number, which computes, and the premise `stops` after the second. So `pageRangeRuns` is stated for any `rest`, and a parser that has a page range inside it can use it as one piece. `written` has its brackets the way the text groups them, and `List.appendAssoc` moves them to where the chain takes the first number off the front. `Parse.runsRun` then gives the statement about the whole input, where nothing follows.

For a program that reads in two passes ([Lex, then parse](08-abilities.md#lex-then-parse)), `Parse.runsTokensLexer` is that statement about `Parse.tokens` with a `Parse.lexer`. You say how the text splits, in steps: each token's characters, the blanks after them, and the token's value. It then asks for what each pass needs:

<!-- snippet: proofs.sw#lexer-reads-back -->
```stitchwort
def side(): {Parse (Parse.Located Nat)} Nat := Parse.one "a number" (token => Some token.value)

def size(): {Parse (Parse.Located Nat)} (Nat, Nat) :=
  let width := side()
  let height := side()
  (width, height)

def readSize (input: Text): {Fail} (Nat, Nat) := Parse.tokens input (() => Parse.lexer Parse.spaces Parse.nat) size

def sizeText (width height: Nat): Text := "${width} ${height}"

theorem numberNotSpace ∀ (number: Nat) (rest: List Char): (number.toText.toList ++ rest).takeWhile Parse.isSpace = [] :=
  let digits := Nat.toTextAllDigits number
  let some := Nat.toTextNotEmpty number
  match written: number.toText.toList with
    | [] => cases
    | [digit, ..more] =>
      let isDigit: digit.isAsciiDigit := cases
      let notSpace: Parse.isSpace digit = False := byFacts
      rewrite notSpace

theorem sizeReadsBack ∀ (width height: Nat):
    Fail.toResult (() => readSize (sizeText width height)) = Ok (width, height) :=
  Parse.runsTokensLexer
    (sizeText width height)
    Parse.spaces
    Parse.nat
    size
    []
    [(width.toText.toList, [' '], width), (height.toText.toList, [], height)]
    (width, height)
    (rewrite List.appendNil height.toText.toList)
    (Parse.runsSpaces [] _ byComputing (numberNotSpace width _))
    (
      Nat.toTextNotEmpty width,
      Parse.runsNatText width _ byComputing,
      Parse.runsSpaces [' '] _ byComputing (numberNotSpace height _),
      Nat.toTextNotEmpty height,
      Parse.runsNatText height _ byComputing,
      Parse.runsSpaces [] _ byComputing byComputing,
      Parse.declinesNat [] byComputing
    )
    (Parse.runsOnThen
      (Parse.runsOne "a number" _ _ width _ byComputing)
      (Parse.runsOnMap (height => (width, height)) (Parse.runsOne "a number" _ _ height [] byComputing)))
```

After the steps and the value come four proofs: that the text is what the steps read, that the blanks at the start are read (none here), that each token and the blanks after it are (with `Parse.declinesNat`, that no token is read at the end), and that the parser reads the tokens. For a text of any number of tokens, the steps and the third proof are written by recursion on them, and `Parse.lexedStepsValues` says that the tokens' values are the steps', wherever each token is. Where the tokens are written with one separator between them, as `words.joinWith " "` does, `Parse.runsTokensSeparated` writes the steps: you give how one token is written, and that `token` and `blanks` read it and the separator.

## The goal at any point, from the command line

To see what a step of a finished proof has to prove, without editing it, ask for the goal at a line and column (counted from 1):

```sh
stitchwort goal --at proofs.sw:42:5
stitchwort goal --at proofs.sw:42        # the line's first character
stitchwort goal --at proofs.sw:42 --json # the same, for a script
```

```
proofs.sw:42:5
in `swapSum`
  a: Nat
  b: Nat
  ⊢ b + a = b + a
```

It names the declaration, then prints the names in scope and `⊢` the goal in a proof, or `expected T` in program code (with `has type U` below it when the expression's own type is different). The point can be anywhere inside an expression: in the body of a `rewrite`, you get the goal after the rules before it; on an expression that fails to check, the goal it was meant to prove.

On a step of a proof, where the goal changes, it shows the goal before the step and after it. A rule of a `rewrite` chain shows the rule as it was used between the two:

```
proofs.sw:12:26
in `multN0M0`, rule 2 of 2 of `rewrite`
  p: Nat
  q: Nat
  before ⊢ q * 0 = 0
  rule   q * 0 = 0
  after  ⊢ 0 = 0
```

The cursor on a rule's `rewrite`, `at` or `in` shows the same step as on the rule itself (with several rules, the first rule's). The other steps are an arm's pattern (the `match`'s goal before, the arm's after, and its pattern's variables marked `+`), a line of a `calc` (what the lines before it prove, and the line's own statement), a lambda's parameter, a `let`'s name, the `then` and `else` of `if h:`, and the signature (the statement to prove, with the parameters). The editor's Goals panel shows the same.

It exits with 0 with an answer and 2 with none (a comment, a blank line, between declarations), and checks the file as `check` does, so it takes as long as that. A file of a project is read in the project from any folder.

## Checking one theorem

In a project with many theorems, `stitchwort check --only` checks just the ones you name, by full name, and the theorems they use:

```sh
stitchwort check --only Shop.Proofs.totalNonNegative
stitchwort check Shop.Proofs --only Shop.Proofs.totalNonNegative,Shop.Proofs.discountBounded
```

The other theorems of those namespaces are left unchecked, and the command says so in its last line (`checked 2 of 49 theorems of the namespaces named: the other 47 were NOT checked`), so it is never mistaken for a full check. For a file that is in no project, give the file too: `stitchwort check --only sizeOfSum proofs.sw`. Definitions, tests and the namespaces the proofs use are checked as usual. A name that is not a theorem is an error. Run a plain `stitchwort check` before you rely on the result: `--only` is for working on a theorem, and for timing it.

## Axioms

A proof is only as good as what it assumes. Stitchwort has one axiom, `Quot.sound` (that equal elements of a quotient type are equal), and `stitchwort axioms` lists the axioms a theorem depends on, through everything it uses:

<!-- output: axioms proofs.sw sumFastIsSum -->
```text
no axioms are used
```

Nothing: the proof assumes nothing. Function extensionality (two functions that agree on every input are equal) is a theorem, proved from `Quot.sound`, so a proof that uses it shows the axiom:

<!-- snippet: proofs.sw#funext -->
```stitchwort
theorem doubleIsTimesTwo: double = (n => 2 * n) := Quot.funext Nat (n => Nat) double (n => 2 * n) twiceIsDouble
```

<!-- output: axioms proofs.sw doubleIsTimesTwo -->
```text
Quot.sound
```

`Function.ext` is that theorem with the function types inferred from the goal, for functions whose result type doesn't depend on the argument. It needs only the pointwise proof, and it proves equations about composites (`∘`, see "Composition" in the functions chapter) the same way: the composite unfolds to a lambda, so each side is checked at a general argument. `Function.leftInverse` states the common case, `g ∘ f = id` from `g (f x) = x`. `Function.thunkEta run` is another: `(() => run ()) = run`, for a program `run` with any abilities. The two aren't equal by computing, so a theorem about `run` proves the same of `() => run ()` with `rewrite Function.thunkEta run then …`.

<!-- snippet: proofs.sw#ext -->
```stitchwort
theorem doubleIsTimesTwoExt: double = (n => 2 * n) := Function.ext twiceIsDouble

theorem addAfterAdd: (n => n + 1) ∘ (n => n + 2) = (n => n + 3) := Function.ext (n => byComputing)
```

`stitchwort axioms` answers for one theorem. A theorem can also check and still be worth little: a lemma it uses may be an unfinished `?`, or its hypotheses may contradict each other, so that it proves its conclusion only for inputs that don't exist (`theorem vacuous (n: Nat) (h: n + 1 = 0): n = 42 := arithmetic` checks). `stitchwort audit` looks at every theorem of a file, a namespace or a project for these and for axioms you didn't allow, and prints a line for each one with a finding:

<!-- output: audit proofs.sw sumFastIsSum -->
```text
audited 1 theorem: 0 failed, 0 with warnings, 1 passed
```

A project can narrow the allowed axioms in its `stitchwort.yaml` ([projects.md](../projects.md)). A warning about hypotheses means the counterexample search found no input that satisfies them, which is evidence and not proof, so read the statement. To answer the warning, add a witness: a theorem with no parameters whose proof is the warned theorem applied directly to values and proofs of its hypotheses. For `theorem rare (n: Nat) (h: n * n = 15241578750190521): n + 0 = n`, that is `theorem rareExample: 123456789 + 0 = 123456789 := rare 123456789 byComputing`. One that only uses the warned theorem inside a longer proof doesn't count. [syntax.md](../syntax.md#auditing-theorems-stitchwort-audit) has the rest.

## A worked example: Advent of Code 2025, day 1

The [aoc/](../../aoc/) project solves Advent of Code puzzles and proves the answers right. Day 1 turns a dial numbered 0 to 99, starting at 50, and part 2 asks how many clicks land on 0 during a list of turns. The program counts them with arithmetic, one turn at a time:

<!-- snippet: ../../../aoc/src/Aoc/Year2025/Day01/Day01.sw@zerosPassed,Dial.zerosDuring -->
```stitchwort
def zerosPassed (turns: List Turn) (startingDial: Dial n): Nat :=
  turns |> .scanLeft startingDial .move |> .toList |> .zipWith turns .zerosDuring |> .sum

def Dial.zerosDuring [n: Nat] (dial: Dial n): Turn → Nat
  | Right distance => (dial.position.value + distance) / Mod.size n
  | Left distance => ((Mod.size n - dial.position.value) % Mod.size n + distance) / Mod.size n
```

That arithmetic is easy to get wrong. The specification, in its own namespace, says what the puzzle says: turn the dial one click at a time, and count the clicks that land on 0:

<!-- snippet: ../../../aoc/src/Aoc/Year2025/Day01/Spec/Spec.sw -->
```stitchwort
--| Day 1, part 2 as the puzzle states it: turn the dial one click at a time, and
--| count the positions after each click that are 0. The proofs (Proofs/Part2.sw)
--| and the tests (Tests/Spec.sw) compare the program's arithmetic count with it.

namespace Aoc.Year2025.Day01.Spec
import Aoc.Year2025.Day01 (..)
import Std (List, Nat)

--| The specification of part 2: turn the dial one click at a time, and count
--| the positions after each click that are 0.
def zerosPassedSpec (turns: List Turn) (startingDial: Dial n): Nat :=
  turns |> .concatMap Turn.clicks |> zerosLandedOn startingDial
```

The theorem, in `Aoc.Year2025.Day01.Proofs`, says they agree for a dial of any size, any start and any turns, and so for the puzzle's answer:

<!-- snippet: ../../../aoc/src/Aoc/Year2025/Day01/Proofs/Part2.sw@zerosPassedCorrect,part2Puzzle -->
```stitchwort
theorem zerosPassedCorrect ∀ [n: Nat]
    (startingDial: Dial n) (turns: List Turn):
    zerosPassed turns startingDial = zerosPassedSpec turns startingDial :=
  zerosPassedFrom startingDial turns

theorem part2Puzzle ∀ (turns: List Turn): solvePart2 turns = zerosPassedSpec turns Dial.start :=
  zerosPassedCorrect Dial.start turns
```

The proof ([Proofs/Part2.sw](../../aoc/src/Aoc/Year2025/Day01/Proofs/Part2.sw)) is about 130 lines: induction on the turns, a lemma for one turn split into clicks, and arithmetic lemmas about one click, with `calc`, `rewrite` and `arithmetic` doing the steps. The day is laid out the way the other days are:

- `Aoc/Year2025/Day01/Day01.sw`, namespace `Aoc.Year2025.Day01`: the program, `parseTurns`, `solvePart1`, `solvePart2` and `main`;
- `Spec/Spec.sw`, `Aoc.Year2025.Day01.Spec`: the specification, written the way the puzzle states it;
- `Proofs/`, `Aoc.Year2025.Day01.Proofs`: the theorems, about the parsed model of the input rather than its text;
- `Tests/`, `Aoc.Year2025.Day01.Tests`: the puzzle's example, edge cases, and the real input through `include`.

`stitchwort run Aoc.Year2025.Day01.main` checks only the program; `stitchwort test Aoc.Year2025.Day01` checks the proofs and runs the tests. [docs/aoc-2025.md](../aoc-2025.md) describes each day's proofs and what was hard about them.

More: [syntax.md](../syntax.md) sections [Goals](../syntax.md#goals-), [`calc`](../syntax.md#calc), [`rewrite`](../syntax.md#rewrite), [`arithmetic`](../syntax.md#arithmetic), [`algebra`](../syntax.md#algebra), [`match`](../syntax.md#match), [Proofs about effectful code](../syntax.md#proofs-about-effectful-code); the design notes [calc-rewrite.md](../proposals/calc-rewrite.md), [omega.md](../proposals/omega.md), [proof-reification.md](../proposals/proof-reification.md) and [indexed-families.md](../proposals/indexed-families.md).

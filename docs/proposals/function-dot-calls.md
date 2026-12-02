# Dot calls on function values (SW-5498)

**Status:** proposed, 2 December 2026: D3859-D3861 for Matt. A paper lane: nothing in
the tree changed. Asked by the AoC 2018 session for Matt.

How claims are marked: **[checked]** read in the code at the place given;
**[measured]** run today with the main checkout's release CLI on a scratch project;
**[cited]** from a page fetched today, linked; **[inferred]** reasoning, not run;
**[estimated]** a number I expect.

## 1. In plain words

**The problem.** AoC 2026 day 2 adds up the distances between neighbouring colours
with `[Red, ..program].zipWithNext.sumBy (uncurry distanceTo)`. Matt asked to write
`distanceTo.uncurry`, which reads left to right like the rest of the chain. Today it
is an error: dot notation finds a function from the type of the value before the
dot, and a function's type has no namespace, so `distanceTo.uncurry` gives
`E-NO-NAMESPACE` ("`distanceTo` is a function, which has no namespace to look
`.uncurry` up in") [measured]. `uncurry` also needs `import Std (uncurry)` in every
file that uses it.

**The change.** A dot call on a value whose type is a function looks in the
`Function` namespace, as one on an equation already looks in `Eq`. `uncurry` moves
there: `distanceTo.uncurry` is `Function.uncurry distanceTo`, and so is every use.
`g.compose f` (which is `g ∘ f`) and the other `Function` definitions whose first
argument is a function become dot calls too, with no new definitions.

**What it should do.** Day 2 reads `….sumBy distanceTo.uncurry`, with no import;
the six AoC files that import `uncurry` lose the import [checked, §2]. The change
to the compiler is a few lines in one file (§3); the term is the same as the prefix
call, so proofs that mention it still match.

## 2. What exists today

**Dot calls** (`crates/elab/src/dot.rs`) [checked]. `e.f a` is `T.f e a`, `e` being
`T.f`'s first explicit argument (D303; D306 makes a `T` in a later place an error,
not a search). `T` comes from the *type-head view* of `e`'s type as written:
`step` (line 70) and `step_value` (87) map a data type to its namespace, a
definition to its own namespace and then, unfolded, to what it stands for (so
`p: Price` tries `Price.show`, then `Nat.show`), an equation to `Std.Eq`
(`TyHead::Eq`, `namespace`, line 309), and a function type (`Term::Pi`,
`Value::Pi`) to `Step::Nothing("a function")`. `find_in_view` turns that into
`E-NO-NAMESPACE` (line 1034). The same lookup serves method sections (`.f`,
`section_partial`, line 1170) and `L-RECEIVER-FIRST` (`receiver_place`, 1655). The
rejection is pinned by `examples/reject/dot-on-function.sw` and the
`E-NO-NAMESPACE` explainer's example (`f.size` on a `Nat → Nat`).

**The `Function` namespace** (SW-5431) [checked]: `std/core/Function.sw`, loaded
with the core, has `Function.compose (g: b → {e} c) (f: a → {e} b)` (written
`g ∘ f`, `g << f`, `f >> g`) and four laws; the library file
`std/Function/Function.sw` (needs `import Std (Function)`) has `Function.ext`,
`Function.leftInverse` and `Function.involutionInjective`.

**The helpers** [checked, by grep over `.sw` files]:

| Name | Where | Uses outside its definition and test |
|---|---|---|
| `uncurry (f: a → b → c) (pair: (a, b)): c` | `std/core/Helpers.sw:21`, top level, not in the prelude | 7 calls in 6 AoC files (2024 days 8, 13 ×2, 21; 2025 day 8; 2026 day 2 and its `Proofs/Part1.sw`), each with `import Std (…, uncurry)`; 0 in std, `games/rogue`, `tools/fmt`; one sentence in `docs/guide/06-namespaces-and-library.md` |
| `curry`, `flip`, `const` | don't exist | 0 (every `flip`/`const` hit is another thing: `Ordering.flip`, `Image.flip`, `Ring.const`, `Eq`'s `.flipped`) |
| `Function.compose`, `∘`, `<<`, `>>` | `std/core/Function.sw` | 12 lines with `∘` in std (laws and docs), 1 in `tools/fmt`, none in `aoc/` or `games/rogue` |

`uncurry` already accepts a function that performs abilities:
`ps.map (uncurry check)` with `check: Nat → Nat → {Fail} Nat` checks [measured].

## 3. The change in the compiler

In `dot.rs`: a fourth `TyHead`, `Function`, which `step` and `step_value` return for
a `Pi` where they now return `Nothing("a function")`, and which `namespace` maps to
`Std.Function`, exactly as `TyHead::Eq` maps to `Std.Eq`. `receiver_place` then
accepts a `Function.f` whose first explicit parameter is a function. A nickname for
a function type keeps its own namespace first (`r: Rule` with `def Rule := Nat →
Bool` tries `Rule.compose`, then, unfolded, `Function.compose`), as for `Price`.
Extensions work as for any namespace: a program's own `Function.twice`, imported,
is found by `f.twice` [inferred: `visible_extension` is keyed on the namespace].

## 4. What other systems do [cited, fetched 2 December 2026]

- **Lean 4** ([reference, "Function Application"](https://lean-lang.org/doc/reference/latest/Terms/Function-Application/)):
  "As a special case, if an expression is a function, generalized field notation will
  look in the `Function` namespace", and "`Nat.add.uncurry`" is given as "equivalent
  to `Function.uncurry Nat.add`" — Matt's request, word for word. The receiver is
  "the first explicit argument that would not be a type error" (ours is the first
  explicit argument, D306). `Function.comp (f : β → δ) (g : α → β)` takes the outer
  function first, so `f.comp g` is `f ∘ g`; `Function.const` is in `Function`, but
  `flip` is at the top level ([`Init/Prelude.lean`](https://raw.githubusercontent.com/leanprover/lean4/master/src/Init/Prelude.lean),
  [`Init/Core.lean`](https://raw.githubusercontent.com/leanprover/lean4/master/src/Init/Core.lean)).
- **Scala** ([`Function1`](https://www.scala-lang.org/api/current/scala/Function1.html),
  [`Function2`](https://www.scala-lang.org/api/current/scala/Function2.html)): functions
  are objects with methods. `Function2` has `curried` and `tupled` ("instead of 2
  arguments, it accepts a single scala.Tuple2 argument": our `uncurry`).
  `Function1` has both orders: `f compose g` is "this function applied last"
  (`f(g(x))`), `f andThen g` is "this function applied first" (`g(f(x))`).
- **Kotlin** ([lambdas](https://kotlinlang.org/docs/lambdas.html),
  [extensions](https://kotlinlang.org/docs/extensions.html)): a function type may
  have a receiver, `A.(B) -> C`, and is interchangeable with `(A, B) -> C`, so
  `2.intPlus(3)` calls a function value as if it were a method of `2`. That is a
  dot call *with* a function, not *on* one. Neither page says whether an extension
  function may take a function type as its receiver; I didn't confirm it elsewhere.

So the two languages with namespaced dot calls and plain function types (Lean) or
function objects (Scala) both allow `f.uncurry`/`f.tupled`, and both read
`f.compose g` as `f ∘ g`.

## 5. The questions in the ticket

**Record fields holding functions.** With `type Ops = { step: Nat → Nat, … }`,
`o.step 3` looks `step` up on `Ops`, as now: the receiver `o` is a record, not a
function. Only the *value* of the field is a function, so `o.step.compose double`
is `Function.compose o.step double`. A field named like a `Function` definition
(`o.uncurry`) is the field. No case reads differently from today; only calls that
are errors today gain a meaning [inferred from the view in §2].

**Method sections.** `.uncurry` is `x => x.uncurry`, so `fs.map .uncurry` turns a
list of two-argument functions into functions of pairs once the elements' type is
known, through the same lookup (`section_partial`). Like any section, it waits for
that type. Nothing else changes.

**Dependent functions.** `(x: A) → B x` is a `Pi` too, so it gets the `Function`
namespace (as in Lean). The non-dependent definitions (`uncurry`, `compose`) then
fail with a type mismatch rather than `E-NO-NAMESPACE`, which is the more accurate
message. A `∀` proof is a dependent function: `h.flipped` on `h: ∀ (n: Nat) => n =
n` is `E-NO-NAMESPACE` today [measured] and would be `E-UNKNOWN-FIELD` ("no
`flipped` in `Function`"). That message should keep a note for the case: `h` is a
proof for every `n`; apply it first, `(h n).flipped`. `¬p` is `Not p`, a
definition: `Not`'s namespace is tried first, then `Function`.

**Effectful functions.** `a → {e} b` is a `Pi` with a row; it gets the namespace
the same way. `Function.compose` is row-polymorphic already; `uncurry` accepts an
effectful function today [measured] and keeps that when moved. Nothing to decide.

**Which argument is the receiver.** The first explicit one (D306), so
`g.compose f` is `Function.compose g f`, `g ∘ f`, "g after f", as in Lean's
`f.comp g` and Scala's `f compose g`. Someone reading the chain left to right may
expect `f.compose g` to run `f` first, which is Scala's `andThen`. Options: (a)
keep `compose` as it is and add nothing: forward composition is already `f >> g`;
(b) add `Function.andThen` so `f.andThen g` is `g ∘ f`, a fifth spelling of
composition, and `andThen` already means something else in `Ordering.andThen` and
`Decidable.andThen`; (c) reverse `compose`'s arguments, against Lean, Scala, OCaml's
`Fun.compose` and the `∘` it is written as. I recommend (a). `g.compose f` is
allowed because it falls out, not taught: the guide keeps `∘` and `>>`, and goals
keep printing `g ∘ f`.

**Which functions move or get aliases.** `uncurry` moves to `std/core/Function.sw`
as `Function.uncurry`, its doc and test with it, and the top-level name goes rather
than staying as an alias: one name for one thing, and the move is a sweep of 7
calls, 6 imports, a test and a guide sentence (D2303: migration cost doesn't
count). In core, so `f.uncurry` needs no import. The AoC call sites become
`.sumBy distanceTo.uncurry`, `.map Connection.between.uncurry`,
`.flatMap antinodesOf.uncurry` [inferred; the hashes of those definitions change,
the terms are the same applied function]. `curry`, `flip` and `const` aren't
added: nothing in the repo would use them (§2), `x => c` is as short as `const c`,
and each can be added when a program wants it (SW-2845's review suggested `curry`
with its round-trip lemmas). The library `Function` definitions become dot calls
on their own: `List.reverse.involutionInjective List.reverseReverse xs ys h`
(`std/List/Map.sw:234`) and `halfTwice.ext` would check; the first reads well, the
second doesn't, and nothing obliges anyone to write it.

**A lint or quick-fix `uncurry f` → `f.uncurry`.** Not needed if the top-level name
goes: there is nothing left to rewrite, and `E-UNKNOWN-NAME` on `uncurry` should
name `Function.uncurry` and the dot form in its note (as for other names that
live in a namespace). If Matt prefers to keep the alias, a fix like `L-TO-SET`
(`Set.fromList xs` → `xs.toSet`) is the precedent, at about 30 lines. `L-COMPOSE`
(`x => g (f x)` → `g ∘ f`) is the nearer cousin: a lint that suggested `f.uncurry`
for `((a, b)) => f a b` would be its pair analogue, but `uncurry`'s own doc says a
lambda that names the parts often reads better, so I don't propose one.

## 6. Costs

- **Compiler** [estimated]: about 15 lines in `dot.rs` (§3) and the `∀`-proof note;
  `E-NO-NAMESPACE`'s explainer and note lose "a function", and its example becomes
  a stuck type family; `examples/reject/dot-on-function.sw` becomes an accept
  example (`distanceTo.uncurry`, `fs.map .uncurry`, `o.step.compose f`, an
  effectful `uncurry`), and its reject twin is the `∀` proof's message.
- **Elaboration time**: none for programs that check today; the view takes one
  more branch where it used to stop [inferred].
- **Hashes**: moving `uncurry` changes the hash of `Std.uncurry`'s users (six AoC
  days) and the core's snapshot; D2303 says that doesn't count.
- **Formatter**: no syntax changes, so neither formatter changes; `f.uncurry` is
  an ordinary dot call [inferred].
- **Docs**: `docs/syntax.md`'s dot-notation section and the guide's chapter 6
  gain a sentence each: a function's dot calls look in `Function`.

## 7. Recommendation

Give function types the `Function` namespace for dot calls, every `Pi` (dependent
and effectful ones included), with a note on the `∀`-proof message; move `uncurry`
to `Function.uncurry` in core with no alias, and sweep its seven uses to the dot
form; keep `Function.compose`'s order and add no `andThen`, `curry`, `flip` or
`const`. One Opus lane (dot notation is core elaboration, D2506) of about 30 min,
the sweep included [estimated from the dot-notation lanes' actuals].

## 8. Questions for Matt

**D3859. Should `f.name` on a function look `name` up in `Function`, so
`distanceTo.uncurry` works?** [rec: yes]

- *The problem.* Dot calls find a function from the type of the value before the
  dot, and functions have no namespace, so `distanceTo.uncurry` is an error and
  chains break into `(uncurry distanceTo)`.
- *The change.* A value whose type is a function (any function, also dependent or
  effectful) looks in `Function`, as an equation looks in `Eq`; Lean does exactly
  this, with `Nat.add.uncurry` as its example.
- *What it should do.* `….sumBy distanceTo.uncurry`; `g.compose f` and
  `fs.map .uncurry` work too; nothing that checks today changes meaning, and the
  compiler change is about 15 lines [estimated].

**D3860. Move `uncurry` to `Function.uncurry`, with no top-level name left?**
[rec: yes]

- *The problem.* `uncurry` is a top-level name every user must import, and
  keeping it beside a `Function.uncurry` would give the same thing two names.
- *The change.* It moves to the core `Function` file; the seven AoC uses become
  `f.uncurry` and lose their imports; no lint is needed, since no old spelling
  is left, and the unknown-name error points at the new one.
- *What it should do.* `f.uncurry` with no import anywhere; six AoC days' hashes
  change (migration cost doesn't count, D2303).

**D3861. Keep `g.compose f` meaning `g ∘ f` ("g after f"), and add no `andThen`,
`curry`, `flip` or `const` for now?** [rec: yes]

- *The problem.* Read left to right, `g.compose f` might seem to run `g` first;
  Scala offers `f.andThen g` for that order.
- *The change.* None: `compose` keeps the order of `∘` (as Lean and Scala's
  `compose` do), the forward order stays `f >> g`, and the other helpers wait for
  a program that needs them (none does today).
- *What it should do.* One meaning per word, composition keeps its three spellings
  plus the dot form, and nothing new to learn until it's needed.

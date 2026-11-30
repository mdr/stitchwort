# Proposal: an `Emit` ability

**Status:** design note, 30 November 2026. Ticket SW-5266 (Opus, paper).
Nothing in the compiler or std changes. Matt's request the same day: "an
emit ability, where you can emit records ... you collect a list at the end
of your ability computation that's everything you've emitted along the way.
I guess it's like the writer monad, but you're appending to a collection of
items." A `State` ability is a separate note (SW-5265).

Every Stitchwort example below was checked with the main checkout's release
binary (`main` at `81e7ff786`); the probe project is described in
[Appendix A](#appendix-a-the-probe). Claims about other languages cite a
source; **[unverified]** marks one I couldn't confirm.

## 0. Summary

- **What it is.** `ability Emit (a: Type) where emit: a → {Emit a} ()`.
  Code says `Emit.emit x` wherever it finds something worth reporting; a
  handler outside decides what happens to the items: collect them in
  order (`Emit.toList`), fold them (`Emit.fold`), or act on each as it comes
  (`Emit.forEach`, for printing or forwarding to another ability).
- **It works today, as a user-written ability, with no compiler change.**
  The probe defines it and its handlers in about 50 lines, and its tests and four
  lemmas all check, including the Writer law "emitting from `t` and then
  `u` collects `t`'s items then `u`'s" for every `t` and `u`
  (`itemsAppend`, 4 lines, by induction on the computation with std's
  `Effect.AlwaysTree`).
- **Speed, measured:** a million items in 0.41 s (reversed accumulator)
  or 1.27 s (consing in the handler), against 0.20 s for the plain
  recursive list. The guide's own logging example, which appends each
  message with `said ++ [message]`, is quadratic: 40,000 messages take
  6.6 s; the accumulator handler does 20,000 in 0.11 s, where the guide's
  takes 1.9 s.
- **Other languages** (§1) agree on the shape: Unison's `Stream` ability
  is almost exactly this, and Effekt ships an `emit` effect with the same
  handlers; Koka and Flix teach handlers with it; OCaml 5 and Eff build
  generators from it. Haskell's `Writer` is the monoid-generalised
  version, whose space leaks led its libraries to a CPS Writer and to an
  element-wise `Output` effect, which is `Emit` again.
- **Use (§3): modest.** The real wins are a handful: the guide's `Log`
  example (taught to every newcomer, and quadratic), interpreters that
  print (2024 day 17), the roguelike's turn messages, and logging or
  tracing a search. Most list-building in AoC is already a `flatMap` or a
  comprehension and reads better that way; the formatter's accumulators
  sit under proofs and inside backtracking parsers, where `Emit` would be
  wrong. Estimate: 5 to 10 sites in the repo would read better, plus every
  future "collect the log" handler a user would otherwise write.
- **Recommendation (§4): build it, small**, as `Std.Emit` beside
  `Std.Each`: the ability, `toList`, `items`, `fold`, `forEach`, the
  open-row versions, a dozen lemmas, and the guide's `Log` example moved
  onto it. List only: `fold` covers sums, counts and sets without a
  `Monoid` interface, which std doesn't have. It complements `Each` and
  `Stream` and duplicates neither (§2.2). About one lane, 30 to 45 min.

## 1. How other languages do it

Checked against each language's docs, library source or package
listing, 30 November 2026 (links inline). The short version: every
effect language that has handlers ships or teaches this ability with one
operation per item, `emit: a → ()`, and leaves the result's shape to the
handler. Haskell's `Writer` is the one built around a monoid instead, and
its libraries have spent years working round the space and time problems
that brought.

| Language | Operation | Handlers in the library or docs | Builds the list by |
|---|---|---|---|
| Unison | `Stream.emit: e →{Stream e} ()` | `toList`, `toListWithResult` (items and result), `fold`, `foldBalanced`, `foreach`, `map`, `filter`, `take`, `pipe`, `uncons` | snoc (`:+`) onto a finger tree, constant time; `toArray` into a doubling array |
| Effekt | `effect emit[A](item: A): Unit` | `list::collect`, `list::returning::collect` (result and items), `array::collect`, `for`, `map`, `sum`, `count`, `limit`, `tee`, `zip` | consing after `resume` returns (in order, a frame per item); or a doubling array |
| Koka | `effect fun emit(msg: string): ()` (the tour); `effect yield<a>` (samples) | `emit-console` prints; `emit-collect` collects; `foreach` with `ctl yield` can stop early | a reversed accumulator in a local `var`, reversed once at `return` |
| Flix | `eff Emit[t] { def emit(x: t): Unit }` (docs) | `collect` | `x :: resume()`, in order, not tail-recursive |
| OCaml 5 | `Yield: a -> unit t`, a local effect | the manual's `invert` turns an iterator into a lazy `Seq.t` | no list: one `Seq.Cons` per item, on demand |
| Eff | `Yield: int -> int` (example) | a handler that suspends at each item (`Susp (x, k)`) | no list: a resumable iterator |
| Haskell | `tell: Monoid w => w -> WriterT w m ()` | `runWriterT`; `effectful`'s `Output` with `runOutput` | `<>` on the monoid; `Output` keeps a reversed list |
| Lean 4 | none in core (Mathlib has `WriterT`) | Mathlib's `WriterT` | `append`; `Array.push` is the usual builder |
| Python, JS, C# | `yield`, `yield`, `yield return` | the generator is a lazy iterator; `list(g)`, `Array.from(g)`, `.ToList()` collect | the consumer's growable array |

**Unison is closest to the request.** Its base library's `Stream`
ability (`@unison/base` 7.21.0, `data.Stream`, via the [Share
API](https://api.unison-lang.org/users/unison/projects/base/releases/7.21.0/browse?namespace=data.Stream))
is `structural ability Stream e where emit : e ->{Stream e} ()`, and a
stream is a thunk `'{g, Stream a} r`, so it ends with a result as well as
its items, as here. `toListWithResult: '{g, Stream a} r ->{g} ([a], r)`
is `foldWithResult (:+) []`; `fold` is a strict left fold; `foreach`,
`map`, `filter` and `flatMap` transform; `uncons` gives the first item and
the rest as a continuation, for pulling. Appending at the end is fine
there because Unison's list "is a finger tree" and `:+` takes constant
time ([collections docs](https://github.com/unisonweb/unison/blob/trunk/docs/mcp/learn/lang/collections/list.md)).

**Effekt ships `emit` in its standard library**
([stream.effekt](https://github.com/effekt-lang/effekt/blob/main/libraries/common/stream.effekt)):
`effect emit[A](item: A): Unit`, "the effect for emitting an item … in a
push stream", with a pull-side partner `next`. `list::returning::collect`
returns `(R, List[A])` with the clause `v => val (r, vs) = resume(());
(r, Cons(v, vs))`
([list.effekt](https://github.com/effekt-lang/effekt/blob/main/libraries/common/list.effekt)):
exactly the probe's `toList`, in order with no reverse, at a stack frame
per item. Its folds are specialised (`sum`, `product`, `count`); no
monoid.

**Koka's tour** ([the Koka book](https://koka-lang.github.io/koka/doc/book.html),
source [tour.kk.md](https://github.com/koka-lang/koka/blob/dev/doc/spec/tour.kk.md))
introduces handlers with `effect fun emit(msg : string) : ()` and notes
that "a _writer_ effect is quite common where values are collected by a
handler". Its `emit-collect` handler keeps a reversed list in a local
`var` and reverses it at `return`; `emit-console` prints each one. The
samples' [yield.kk](https://github.com/koka-lang/koka/blob/dev/samples/handlers/yield.kk)
has the polymorphic `effect yield<a>`, and
[basic.kk](https://github.com/koka-lang/koka/blob/dev/samples/handlers/basic.kk)'s
`foreach` stops early by not resuming.

**Flix's docs** ([Polymorphic Effects](https://doc.flix.dev/polymorphic-effects.html))
use `eff Emit[t] { def emit(x: t): Unit }` as their example of a
polymorphic effect, with `collect` handling it by `x :: resume()`. Its
`Iterator` (a separate, lazy type) has `foldMap` with a `Monoid`
([Iterator.flix](https://github.com/flix/flix/blob/master/main/src/library/Iterator.flix)).

**OCaml 5 and Eff use the same effect for generators.** The OCaml manual's
"Control inversion" section ([effects](https://ocaml.org/manual/5.3/effects.html))
declares a local `Yield : a -> unit t` and turns any internal iterator
`(a -> unit) -> unit` into a lazy `Seq.t`, one continuation per item; the
sequence is usable once, since OCaml's continuations are one-shot. Eff's
[yield.eff](https://github.com/matijapretnar/eff/blob/master/examples/yield.eff)
suspends at each `Yield` into an iterator value. Neither collects to a
list in its examples; laziness is the point. Stitchwort's continuations
are multi-shot and its handlers are folds over a finite tree, so the lazy
form is available to a handler but buys nothing for a total producer.

**Haskell: Writer and its space leaks.** `tell :: (Monoid w, Monad m) =>
w -> WriterT w m ()`. The strict Writer's docs say "it is not possible to
achieve constant space behaviour with this transformer: for that, use
Control.Monad.Trans.Writer.CPS instead"
([Strict](https://hackage-content.haskell.org/package/transformers-0.6.3.0/docs/Control-Monad-Trans-Writer-Strict.html)),
and the CPS version, added in transformers 0.5.6.0 in 2019
([changelog](https://hackage.haskell.org/package/transformers-0.6.3.0/changelog)),
"builds its output strictly and uses continuation-passing-style to achieve
constant space usage"
([CPS](https://hackage-content.haskell.org/package/transformers-0.6.3.0/docs/Control-Monad-Trans-Writer-CPS.html)).
The `effectful` library's Writer warns that left-associated `<>` makes it
unsuitable "in particular, [for] the standard list type", and says "if you
just want to accumulate values, use Effectful.Output.Static.Local.Array or
…List" ([Writer.Static.Local](https://hackage-content.haskell.org/package/effectful-core-2.7.1.2/docs/Effectful-Writer-Static-Local.html)).
That `Output` effect, `output :: o -> Eff es ()` and `runOutput :: … ->
Eff es (a, [o])`, keeps a reversed list and reverses it at the end
([source](https://hackage.haskell.org/package/effectful-core/docs/src/Effectful.Output.Static.Local.List.html)):
the Haskell ecosystem arrived at `Emit` by way of `Writer`. Elsewhere,
`streaming` and `conduit` have `yield` with a `toList`/`consume` that
keeps the result ([Streaming.Prelude](https://hackage.haskell.org/package/streaming/docs/Streaming-Prelude.html),
[Data.Conduit](https://hackage.haskell.org/package/conduit/docs/Data-Conduit.html)),
and `DList` gives O(1) snoc for hand-written appends
([Data.DList](https://hackage.haskell.org/package/dlist/docs/Data-DList.html)).

**Lean 4** has no `WriterT` in core or Batteries (a code search found none,
so likely but not certain). Mathlib's
([Writer.lean](https://github.com/leanprover-community/mathlib4/blob/master/Mathlib/Control/Monad/Writer.lean))
is `M (α × ω)` with `tell`, and its doc gives the reason it accepts
`[EmptyCollection ω] [Append ω]` as well as a monoid: "In practice,
however, `WriterT` is used for logging and creating lists so restricting
to monoids with `Mul` and `One` can make `WriterT` cumbersome to use."
In-order collection in Lean programs is usually `Array.push`, which is
destructive when the array is unshared
([Arrays](https://lean-lang.org/doc/reference/latest/Basic-Types/Arrays/)).

**Python, JavaScript and C#** have `yield` in the language: calling the
function makes a suspended iterator, and each `yield` hands one value to
whoever is pulling
([Python](https://docs.python.org/3/reference/expressions.html#yield-expressions),
[MDN](https://developer.mozilla.org/en-US/docs/Web/JavaScript/Reference/Statements/function*),
[C#](https://learn.microsoft.com/en-us/dotnet/csharp/language-reference/statements/yield)).
The collecting handler is the library's `list(g)`, `Array.from(g)` or
`.ToList()`. They are one fixed handler (pull, lazily) for one fixed
effect; there is no way to install a different one.

**What this says for Stitchwort.**

- One item per operation, with the handler choosing list, fold or
  per-item action: every effect language agrees. A monoid at the centre
  is Haskell's design, and both Haskell's libraries and Mathlib moved
  away from it for the list case.
- Keep the result alongside the items (Unison's `toListWithResult`,
  Effekt's `returning::collect`, `streaming`'s `toList`).
- In-order collection without quadratic appends is done one of four
  ways: a reversed accumulator (Koka, `effectful`), consing after
  `resume` returns (Effekt, Flix), a finger tree (Unison), or a growable
  array (Effekt, Unison, Lean). Stitchwort has lists and no mutable
  arrays, so the first two; §2.6 measures both.

## 2. How it fits Stitchwort

### 2.1 What exists

- **Abilities with a type parameter exist**: `Parse (t: Type)` in std,
  `State (s: Type)` in `examples/accept/abilities.sw`. So `emit` can be an
  ordinary operation of `Emit a`; it isn't a polymorphic operation, which
  abilities.md excludes ("Polymorphic operations"), and needs none of the
  `fork`/`stop` encoding `Each` uses.
- **One instance per row.** A row holds at most one instantiation of each
  ability, so `{Emit Nat, Emit Text}` is refused (abilities.md, "Labels",
  `E-DUPLICATE`). A computation emits one type of item. Two streams of
  output need a sum type (`type Event = | Hit … | Moved …`), or a second
  ability declaration. Koka handles this with duplicate labels and
  masking; abilities.md defers that "only if a real example needs it".
- **People already write it, by hand, each time.** The language guide's
  chapter 8 (`docs/guide/examples/abilities.sw`) and the feature tour
  (`web/guide/17-abilities.sw`) teach handlers with `ability Log where say:
  Text → {Log} ()` and a `collectLog` handler that appends with `said ++
  [message]`. There are further `Log`, `Say` and `Emit` abilities in
  `examples/accept/` (abilities, effect-rows, dot-notation, list-spread,
  and-or-not, multiline-if) and `bench/effect-runtime/shapes.sw`, and a
  monomorphic `Yield` in the streams probe
  (`docs/proposals/streams/src/Probe/Yield.sw`). Each is a copy of the same
  four lines.
- **`IO.simulate` is an emit handler for `IO.print`**: it records what a
  program prints and returns it as a `List Text`. `Emit.forEach IO.print`
  is the other direction.

### 2.2 Relation to `Each`, `Stream` and the streams decisions

- **`Each` is not this; it's its partner.** `Each` *chooses* (an operation
  that is answered more than once, `fork`), and its handler collects the
  *results* of every branch. `Emit` *produces* (an operation answered with
  `()` once), and its handler collects what was produced along one run.
  In list-monad terms `Each` is `flatMap` over choices; `Emit` is the
  writer half. They compose, and the handler order says which log you
  get (checked, `Probe.WithEach`):

  ```
  def search (): {Each, Emit Nat} Nat :=
    let n := each [1, 2, 3, 4]
    Emit.emit n
    require (n % 2 == 0)
    n * 10

  -- Emit outside Each: one log of every choice tried, abandoned ones too.
  test "emit outside each" := Emit.toList (() => Each.collectIn search) == ([20, 40], [1, 2, 3, 4])
  -- Emit inside Each: each surviving choice keeps its own items.
  test "emit inside each" := Each.collect (() => Emit.toListIn search) == [(20, [2]), (40, [4])]
  ```

  A producer that only emits could be faked with `Each` (`emit x` as
  "fork: one more result is `x`"), but `Each` gives no way to say "and
  finish with this result", and its handler pays for a `fork` per item.
  Neither subsumes the other.
- **`Stream` (std, D3770, D3775) is a different thing**: an *infinite*,
  pure value read with `head`, `tail` and `at`, with equality as `=`. An
  `Emit` computation is *finite* (it is total, like every ability
  computation outside `Partial`) and runs to the end before a `toList`
  handler returns. `forEach` handles each item as it is emitted, which is
  how an endless producer would be consumed, but an endless producer is
  `{Emit a, Partial}`, and nothing can be proved about it (streams.md
  §1.4, the `Yield` probe, `E-PARTIAL`).
- **The streams decisions.** D3770 (streams in std as a library), D3771 (no
  coinductive types in the kernel) and D3775 (which replaced D3772: the
  stream that keeps its reader's place) are about infinite pure values.
  `Emit` doesn't depend on any answer to them and doesn't pre-empt one.
  Where they meet: streams.md §4.3 option (c), producers as `{Yield a,
  Partial}` loops, is `Emit` plus `Partial`, and was set aside because
  `Partial` computations can't be proved about. `Emit` without `Partial`
  is the finite case of that option, and proofs work (§2.5). A later
  `Stream.fromEmit` for finite producers, or an `Emit`-based `take n` over
  a `Partial` producer, would join the two; neither is needed now.

### 2.3 The sketch

The ability and its handlers, as in the probe (`Probe.Emit`; std would
spell the names `Std.Emit`):

```
--| Hands out values one at a time to whoever runs the computation.
ability Emit (a: Type) where
  emit: a → {Emit a} ()

--| The result and everything emitted, in emission order.
def Emit.toList (prog: () → {Emit a} r): Pair r (List a) :=
  handle prog() with
    | return x => (x, [])
    | Emit.emit y, k => Emit.consSnd y (k ())

def Emit.consSnd (y: a) (p: Pair r (List a)): Pair r (List a) := (p.fst, [y, ..p.snd])

--| Only the items.
def Emit.items (prog: () → {Emit a} r): List a := (Emit.toList prog).snd

--| Fold the items as they come.
def Emit.fold (init: s) (step: s → a → s) (prog: () → {Emit a | e} r): {e} Pair r s :=
  let run: s → {e} Pair r s :=
    handle prog() with
      | return x => acc => (x, acc)
      | Emit.emit y, k => acc => k () (step acc y)
  run init

--| Handle each item as it comes, with any abilities.
def Emit.forEach (f: a → {e} ()) (prog: () → {Emit a | e} r): {e} r :=
  handle prog() with
    | return x => x
    | Emit.emit y, k =>
      f y
      k ()
```

- **`toList` returns the pair** `(result, items)`, as `IO.simulate` does
  (it puts the output first; std should pick one order for both: §4,
  D-c). `items` drops the result, for the common `() → {Emit a} ()`
  producer.
- **Two versions of `toList`**, as `Each` has `collect` and `collectIn`:
  the closed-row one above, whose clause is a pure function of `k ()` so
  its lemmas compute (each-ability.md, "Why two handlers"), and
  `toListIn: (() → {Emit a | e} r) → {e} Pair r (List a)` for other
  abilities passing through.
- **`fold` is the monoid version without a `Monoid`.** Std has no
  `Monoid` interface (its interfaces are `Show`, `Finite`, `Add`, `Mul`,
  `Ord`, `DecEq`, `Args.Value`). `Emit.fold 0 (+)` sums,
  `Emit.fold 0 (n _ => n + 1)` counts, `Emit.fold Set.empty Set.insert`
  collects a set. A `Monoid`
  interface would add an `instance` per type and laws to prove, for the
  same programs; Haskell's experience with `Writer`'s monoid (§1) is the
  argument against putting it at the centre. If a `Monoid` interface
  arrives for other reasons, `Emit.concat [Monoid a]` is one line on top.
- **`forEach` forwards.** `Emit.forEach IO.print` prints as it goes;
  `Emit.forEach (x => Emit.emit (f x))` is `map` on a producer;
  `Emit.forEach (x => if p x then Emit.emit x else ())` is `filter`. (A
  handler's clause performs in the outer row, so this re-emits to the
  next `Emit` handler out, as `Fail.context`'s `fail` does.)
- **`List.forEach xs Emit.emit`** turns a list into a producer, with no new
  function: `Emit.items (() => [1, 2, 3].forEach Emit.emit) == [1, 2, 3]`.

### 2.4 With `Fail`

The handler order decides whether items emitted before a failure survive,
as it does for `Abort` with `Each` (checked, `Probe.Emit`):

```
-- Fail outside Emit: the failure wins and the items are lost.
test "fail outside" :=
  Fail.toResult (() => Emit.toListIn (() => (Emit.emit 1; (Fail.fail "boom": ()); Emit.emit 2)))
    == (Err "boom": Result (Pair () (List Nat)) Text)
-- Fail inside Emit: the items before the failure are kept.
test "fail inside" :=
  Emit.toList (() => Fail.toResult (() => (Emit.emit 1; (Fail.fail "boom": ()); Emit.emit 2)))
    == ((Err "boom": Result () Text), [1])
```

The second order is the one a log wants ("what happened before it went
wrong"). Std's docs should show both, as `Each`'s tests do with
`Abort`.

**With backtracking, an outside `Emit` keeps what abandoned branches
emitted.** This is right for a trace of a search (the first `Each`
example above) and wrong for output that belongs to the successful parse.
So the formatter's parsers, which accumulate inside `Parse`'s
`mark`/`reset`, are not candidates (§3).

### 2.5 Proofs

The pure reading: `Emit.toList prog` is a function returning a pair, so a
program using `Emit` is specified by what `toList` gives, and the lemmas
turn a handled computation into list operations. All of these check in the
probe (`Probe.Emit`, `Probe.Seq`):

| Lemma | Statement | Proof |
|---|---|---|
| `twoItems` | `Emit.items (() => (Emit.emit x; Emit.emit y)) = [x, y]` | `byComputing` |
| `itemsPure` | `Emit.items (() => v) = []` | `byComputing` |
| `itemsForEach` | `Emit.items (() => xs.forEach Emit.emit) = xs` | induction on `xs`, `Eq.cong (Cons x)` per step |
| `itemsAppend` | `Emit.items (() => (t (); u ())) = List.append (Emit.items t) (Emit.items u)`, for every `t`, `u` | 4 lines + 4 for its helper, below |

```
--| Emitting from `t` and then `u` collects `t`'s items, then `u`'s.
theorem itemsThen ∀ (t u: () → {Emit Nat} ())
    (tree: Effect.AlwaysTree (x => Unit) (t ())):
    Emit.items (() => (t (); u ())) = List.append (Emit.items t) (Emit.items u) :=
  match reify t with
    | return _ => byComputing
    | Emit.emit y, k =>
      match tree with
        | AlwaysCall later => Eq.cong (Cons y) (itemsThen (() => k ()) u (later ()))

--| The same, for any `t`: every computation has a tree.
theorem itemsAppend ∀ (t u: () → {Emit Nat} ()):
    Emit.items (() => (t (); u ())) = List.append (Emit.items t) (Emit.items u) :=
  itemsThen t u (Effect.Always.tree (x => Unit) (t ()) (Effect.alwaysUnit (t ())))
```

`itemsAppend` is the Writer monad's defining law, and it is what makes
`Emit` pleasant to prove about: a producer built from helpers is
specified helper by helper. The same pattern, with a result, gives
`toList (() => k (t ())) = …` (the bind law), and with `fold` the
homomorphism `fold init step` of an append is a `foldLeft`. `match reify`
on a resuming ability needed the `AlwaysTree` route (the proving guide's
SW-3234 note); `Emit` resumes exactly once, so the induction is the
plain one. The probe states them at `Nat`; std would state them for any
`a` and `r`.

Not checked: whether `Each`'s quirk (a metavariable left in `Eq.cong`'s
thunk unless it is written `u =>`) shows up here; it didn't in the probe.

### 2.6 Runtime

Measured with `stitchwort run` (release, the machine backend), one run
each, a producer counting down from 1,000,000:

| Handler | Time |
|---|---|
| plain recursive list, no ability (control) | 0.20 s |
| `toList`, consing in the clause (`[y, ..(k ()).snd]`) | 1.27 s |
| `toListAcc`, reversed accumulator then one `reverse` | 0.41 s |
| `fold 0 (+)` | 0.37 s |
| `forEach`, printing every 200,000th | 0.80 s |
| guide's `collectLog` (`said ++ [message]`), 20,000 / 40,000 | 1.91 s / 6.59 s |
| `toListAcc`, 20,000 | 0.11 s |

- All the std handlers are linear. Collecting in emission order is free
  for the consing handler (the item is consed in front of what the rest
  emitted) and costs one `reverse` for the accumulator one. Neither needs
  a difference list or a builder.
- The accumulator handler is 3× faster, probably because it is a
  state-passing handler, which the runtime loop-fuses (effect-runtime.md,
  D1162 item 5), while the consing one keeps a frame per item, as
  Effekt's and Flix's do (§1) [inferred, not profiled]. So std's `toListIn` should be
  the accumulator form, and the closed-row `toList` the consing form, for
  its lemmas. (Or both the accumulator form, if its lemmas prove as
  easily; a lane would find out.)
- The guide's append-at-the-end handler is quadratic: twice the messages,
  about 3.4 times the time. Every user who copies it gets that.
- JS not measured.

## 3. Use cases

Searched: `aoc/` (all years), `games/rogue`, `tools/fmt`, `apps/`, std,
the guide and the examples, for appends at the end (`++ [x]`), reversed
accumulators (`[x, ..acc]` then `.reverse`), `flatMap` over recursion,
and logs.

**Would read better with `Emit`:**

| Where | What | Notes |
|---|---|---|
| `docs/guide/examples/abilities.sw:19`, `web/guide/17-abilities.sw:12` | `collectLog` with `said ++ [message]` | the guide's handler example; keep `Log` as the teaching ability, but show that std's `Emit.toList` is this handler done right, and fix the quadratic append |
| `aoc/src/Aoc/Year2024/Day17/Day17.sw:128` | `Machine.run` threads `printed` newest first and reverses at `Halt`; `Step` carries an `Option Nat` only so `run` can print | has proofs (`Proofs/Run.sw`), so a conversion is proof work |
| `games/rogue/src/Rogue/Turn.sw:97` | `Outcome.add` appends each monster's events with `outcome.events ++ events` | `moved` is read by later monsters (state, not output); only `events` is `Emit` |
| `examples/accept/*.sw` (six `Log`/`Say` abilities), `bench/effect-runtime/shapes.sw:29` | hand-written emit abilities and handlers | tests of the language; they could stay, but new ones should use std's |
| a search with a trace | `Emit` outside `Each`, §2.2 | no current site; it's what one would write to debug a day |

**Would not:**

- **Most AoC list building.** 199 `flatMap`s in `aoc/`, nearly all
  one-liners over a list (`network.connections.flatMap (c => [c,
  c.reverse])`, 2024 day 23) or a recursion whose result is a list
  (`map.uphill position |> .flatMap (map.trailEnds steps)`, 2024 day 10).
  These read as well or better as they are, and comprehensions cover the
  rest (each-ability.md says the same of `Each`).
- **Accumulators that are read**, not just added to:
  `Rogue/Generate.sw:136` `placeMonsters` checks each new monster against
  those `placed`; 2021 day 4's `drawn ++ [number]` is read by the win
  check. That's `State` (SW-5265).
- **The formatter** (`tools/fmt/src/Syntax/Parser.sw:2089` and a dozen
  others, `found.reverse`): the accumulators run inside `Parse`, which
  backtracks (§2.4), and the parser is a proved tool whose statements are
  about these lists; rewriting it is churn with proof cost and no gain.
- **Std's own loops** (`List.reverseOnto`, `Result.traverseLoop`,
  `Nat.digitsAcc`): written for their lemmas and speed, and pure.
- **Parse's problem list** (`Parse.State.add`, `messages ++ [text]`)
  removes duplicates and is reset at each further point: state.
- **Specs.** The `++ [x]` in `Spec/` files are statements ("read =
  digits ++ [' ', ..colour]"), not loops.

**How many.** Five to ten places in the repo, plus the teaching example.
The case for `Emit` is less "AoC needs it" than "every effects tutorial
writes it, ours writes it quadratically, and Unison and Effekt ship it in
their standard libraries".

### Before and after

**2024 day 17's interpreter** (shape checked as `Probe.Machine`). Before:

```
--| At most `fuel` steps; `printed` is what was output so far, newest first.
def Machine.run (machine: Machine) (program printed: List Nat): (fuel: Nat) → Outcome
  | Zero => OutOfFuel
  | Succ fuel =>
    match machine.step program with
      | Halt => Finished printed.reverse
      | Fault => Faulted
      | Next after None => after.run program printed fuel
      | Next after (Some value) => after.run program [value, ..printed] fuel
```

After: the `Out` instruction emits where it happens (`| Out operand =>
Emit.emit (registers.value operand % 8); Next (machine.advance
registers)`), `Step` loses its `Option`, and:

```
def Machine.run (machine: Machine) (program: List Nat): (fuel: Nat) → {Emit Nat} Outcome
  | Zero => OutOfFuel
  | Succ fuel =>
    match machine.step program with
      | Halt => Finished
      | Fault => Faulted
      | Next after => after.run program fuel
```

with `Emit.toList (() => machine.run program fuel)` at the one caller.
A little shorter, and the "newest first" invariant is gone; but `step`
becomes effectful, and `Proofs/Run.sw` would move onto `itemsAppend`-style
lemmas. Worth it in new code; marginal as a rewrite.

**The roguelike's monster turn** (shape checked as `Probe.Turn`). Before
(`Turn.sw:96`), every attack appends to `events`:

```
def Outcome.add (outcome: Outcome) (monster: Monster) (damage: Nat) (events: List Text): Outcome :=
  { moved = outcome.moved ++ [monster], damage = outcome.damage + damage, events = outcome.events ++ events }
```

After, `Outcome` drops `events`, and the attack says what happened:

```
      Emit.emit "The ${monster.name} hits you for ${damage}."
      actAll dice level player (index + 1) (outcome.add monster damage) waiting
```

with `let (outcome, events) := Emit.toList (() => actAll …)` in
`monstersTurn`. The message plumbing goes, and a later "the orc picks up
the sword" is one line wherever it happens. Again modest.

**The guide's handler.** `collectLog` stays as the example of writing a
handler, with its clause changed to an accumulator and a `reverse` (or
consing, as `Emit.toList` does), and a sentence pointing at `Std.Emit`.

## 4. Recommendation

**Build it, small.** `Std.Emit`, beside `Std.Each`:

- `ability Emit (a: Type) where emit: a → {Emit a} ()`;
- handlers `toList`, `toListIn`, `items`, `fold`, `forEach`;
- lemmas: `toListPure`, `toListEmit` (`emit x; k ()` conses `x`),
  `itemsForEach`, `itemsAppend` and the bind form `toListThen`,
  `foldAppend`; tests with `Fail` both ways and with `Each` both ways;
- `docs/syntax.md` (an `Emit` section after `Each`), the guide's chapter 8
  and the feature tour's `Log` example fixed and pointing at it.

**Shape.** List-based, with `fold` for the monoid cases; no `Monoid`
interface. One item type per row, as abilities are now.

**Relation to the others.** Complements `Each` (choose versus produce;
they compose, and handler order picks the log you want) and `Stream`
(infinite pure values; `Emit` is finite effectful production). Duplicates
neither. It is the finite, provable half of streams.md's option (c), and
doesn't need D3770, D3771 or D3775 answered.

**Cost.** `Std.Each` was one commit (`e5f029fef`, SW-296): 124 lines of
std, an 82-line note, 20 lines of syntax.md, the hash snapshot. `Emit` is
the same size, and the probe has done most of it: one Sonnet lane, about
30 to 45 min, with the orchestrator checking the lemma statements
(D2436). Converting day 17 or the roguelike is optional, a separate small
lane each.

**Decisions for Matt** (only the first is needed before a lane):

- **D-a: add `Std.Emit` as sketched? [rec: yes]** The problem: everyone
  who learns handlers writes this ability by hand, and the guide's version
  is quadratic. The change: a std ability with collecting, folding and
  per-item handlers and the Writer laws proved. What it should do:
  emitting n items costs n (measured: a million in 0.4 s), and producers
  are specified by list equations.
- D-b (the orchestrator's, unless Matt wants it): the name. `Emit` (as
  Matt said; Unison's, Effekt's, Koka's and Flix's operation) over
  `Yield` (Koka's samples, OCaml, Eff; reads as a generator) or
  `Writer`/`Tell` (Haskell; suggests a monoid).
- D-c (the orchestrator's): pair order. `IO.simulate` gives `(output,
  result)`; `toList` above gives `(result, items)`. Std should pick one,
  and `IO.simulate`'s is the existing precedent.

**The strongest case against.** It is four lines anyone can write, and
the repo's real use is a handful of sites; most code that "collects as it
goes" is already a clear `flatMap` or comprehension, or is really state.
Each new std ability is one more thing to learn, and an `Emit` handler is
2 to 6 times slower than building the list directly (measured above), so
it is the wrong tool for hot loops. And the one-per-row limit means a
program with two kinds of output needs a sum type, which a hand-written
`Log` plus `Emit` would avoid. Against that: the lemmas (`itemsAppend` in
particular) are the part a user can't easily write, and having them in
std is what makes a producer cheap to prove about.

## As built (SW-5272, D3821)

`Std.Emit` is `crates/elab/src/std/Emit/Emit.sw`, as sketched in §2.3, with
these differences:

- **Pair order (D-c): items first.** `Emit.toList` returns `(items, result)`,
  as `IO.simulate` returns `(output, result)`; `fold` returns `(folded,
  result)` to match. The orchestrator's call.
- **`toList` conses in its clause** (closed row, so its lemmas compute) and
  **`toListIn` keeps a reversed accumulator** and reverses once, as §2.6
  recommends. They agree on the tests; no lemma relates them.
- **`forEach` cannot forward to another `Emit`.** §2.3 said
  `Emit.forEach (x => Emit.emit (f x))` re-emits to the next handler out. It
  doesn't check: the program's row `{Emit a | e}` would have to hold an
  `Emit b` in `e` (`E-DUPLICATE`). `forEach` is for other abilities (`IO`,
  `Fail`); mapping a producer's items to another kind means emitting a sum
  type.
- **Lemmas:** `toListPure`, `itemsPure`, `itemsEmit`, `itemsTwo`,
  `toListEmit`, `toListFst`, `itemsForEach`, `itemsThen`, `itemsAppend`,
  `foldPure`, `foldEmit`, `foldItems`, `forEachPure`. The bind form
  `toListThen` and `foldAppend` of §4 were not proved.
- **Conversions:** 2024 day 17's `Machine.run` and the roguelike's `actAll`
  (their `step` and `moved` stay pure); see the commits for SW-5272.

## Appendix A: the probe

A small project (`stitchwort.yaml` and seven files) in the lane's scratch folder, checked and tested with
`target/release/stitchwort` at `81e7ff786`:

- `Probe.Emit`: the ability, `toList`, `items`, `toListIn`, `toListAcc`,
  `fold`, `forEach`; 7 tests (2 with `Fail`); `twoItems`, `itemsPure`,
  `itemsForEach`.
- `Probe.Seq`: `itemsThen`, `itemsAppend`.
- `Probe.WithEach`: the two `Each` orders.
- `Probe.Machine`, `Probe.Turn`: the day 17 and roguelike shapes.
- `Probe.Bench`, `Probe.Guide`: the timings of §2.6.

The orchestrator may copy it to `docs/proposals/emit/` as the streams note
did with its probe.

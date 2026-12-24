--| `Emit`: a computation that hands out values one at a time, as Writer
--| does in Haskell and `Stream.emit` in Unison. Code says `Emit.emit x`
--| wherever it finds something worth reporting (a log line, a printed
--| number, an event), and the handler outside decides what happens to the
--| items: collect them in order ([`Emit.toList`]), fold them
--| ([`Emit.fold`]), or act on each as it comes ([`Emit.forEach`]).
--|
--|   import Std (Emit)
--|
--|   def evensUpTo: Nat → {Emit Nat} ()
--|     | Zero => Emit.emit 0
--|     | Succ m =>
--|       evensUpTo m
--|       if (Succ m) % 2 == 0 then Emit.emit (Succ m) else ()
--|
--|   test "the evens up to 8" := Emit.items (() => evensUpTo 8) == [0, 2, 4, 6, 8]
--|
--| A row holds one `Emit` of one item type, so a computation emits one kind
--| of item; for several kinds, emit a sum type. Proofs about a producer
--| turn the handler into list operations: [`Emit.itemsAppend`] says that
--| running `t` and then `u` collects `t`'s items and then `u`'s, and
--| [`Emit.itemsForEach`] that emitting each element of `xs` collects `xs`.
--|
--| Which items survive depends on the order of the handlers, as for
--| `Each`: with `Fail.toResult` inside `Emit.toList`, the items emitted
--| before a failure are kept; with `Fail.toResult` outside, they are lost.

import Effect.AlwaysTreeOf (AlwaysCall)

--| The one operation: report `x`, and carry on.
-- (docs/proposals/emit-ability.md)
ability Emit (a: Type) where
  emit: a → {Emit a} ()

--| Everything emitted, in emission order, and the computation's result, in
--| that order: items first, as in [`IO.simulate`]'s (output, result).
--| `k ()` is a plain function here, so the clause performs nothing and its
--| lemmas compute; for a computation that uses other abilities, use
--| [`Emit.toListIn`].
def Emit.toList (prog: () → {Emit a} r): Pair (List a) r :=
  handle prog() with
    | return x => ([], x)
    | Emit.emit y, k => Emit.consFst y (k ())

--| The pair with `y` put in front of its items.
def Emit.consFst (y: a) (p: Pair (List a) r): Pair (List a) r := ([y, ..p.fst], p.snd)

--| Only the items, for a producer whose result is `()`.
def Emit.items (prog: () → {Emit a} r): List a := (Emit.toList prog).fst

--| Everything emitted, in order, and the result, inside other abilities,
--| which pass through. It keeps the items newest first and reverses them
--| once at the end, so n items cost n steps, and the computation can run
--| in a loop.
def Emit.toListIn (prog: () → {Emit a | e} r): {e} Pair (List a) r :=
  let run: List a → {e} Pair (List a) r :=
    handle prog() with
      | return x => acc => (acc.reverse, x)
      | Emit.emit y, k => acc => k () [y, ..acc]
  run []

--| Fold the items as they come, from `init`, and return the folded value
--| and the result. `Emit.fold 0 (+)` sums, `Emit.fold 0 (n _ => n + 1)`
--| counts, `Emit.fold Set.empty Set.insert` collects a set.
def Emit.fold (init: s) (step: s → a → s) (prog: () → {Emit a | e} r): {e} Pair s r :=
  let run: s → {e} Pair s r :=
    handle prog() with
      | return x => acc => (acc, x)
      | Emit.emit y, k => acc => k () (step acc y)
  run init

--| Handle each item as it comes, with any abilities, and return the
--| computation's result. `Emit.forEach IO.print` prints each item;
--| `Emit.forEach (x => Emit.emit (f x))` re-emits to the next `Emit` out.
def Emit.forEach (f: a → {e} ()) (prog: () → {Emit a | e} r): {e} r :=
  handle prog() with
    | return x => x
    | Emit.emit y, k =>
      f y
      k ()

-- The lemmas: a handled producer is a list.

--| A computation that emits nothing collects no items.
theorem Emit.toListPure ∀ (v: r): (Emit.toList (() => v): Pair (List a) r) = ([], v) := byComputing

--| The items of a computation that emits nothing.
theorem Emit.itemsPure ∀ (v: r): (Emit.items (() => v): List a) = [] := byComputing

--| One `emit` collects its item.
theorem Emit.itemsEmit ∀ (x: a): Emit.items (() => Emit.emit x) = [x] := byComputing

--| Two emits collect both, in order.
theorem Emit.itemsTwo ∀ (x y: a): Emit.items (() => (Emit.emit x; Emit.emit y)) = [x, y] := byComputing

--| `emit x` before `k` puts `x` in front of `k`'s items and keeps `k`'s result.
theorem Emit.toListEmit ∀ (x: a) (k: () → {Emit a} r):
    Emit.toList (() => (Emit.emit x; k ())) = ([x, ..(Emit.toList k).fst], (Emit.toList k).snd) :=
  byComputing

--| `toList`'s items are `items`.
theorem Emit.toListFst ∀ (prog: () → {Emit a} r): (Emit.toList prog).fst = Emit.items prog := byComputing

--| Emitting each element of `xs` collects `xs`.
theorem Emit.itemsForEach ∀ (xs: List a): Emit.items (() => xs.forEach Emit.emit) = xs := match xs with
  | [] => byComputing
  | [x, ..rest] => Eq.cong (Cons x) (Emit.itemsForEach rest)

--| Running `t` and then `u` collects `t`'s items, then `u`'s, given that
--| `t` ends in every branch (its tree). By induction on that tree.
theorem Emit.itemsThen ∀ (t u: () → {Emit a} ())
    (tree: Effect.AlwaysTree (x => Unit) (t ())):
    Emit.items (() => (t (); u ())) = List.append (Emit.items t) (Emit.items u) :=
  match reify t with
    | return _ => byComputing
    | Emit.emit y, k =>
      match tree with
        | AlwaysCall later => Eq.cong (Cons y) (Emit.itemsThen (() => k ()) u (later ()))

--| The Writer law: running `t` and then `u` collects `t`'s items, then
--| `u`'s, for every `t` and `u`.
theorem Emit.itemsAppend ∀ (t u: () → {Emit a} ()):
    Emit.items (() => (t (); u ())) = List.append (Emit.items t) (Emit.items u) :=
  Emit.itemsThen t u (Effect.Always.tree (x => Unit) (t ()) (Effect.alwaysUnit (t ())))

--| A computation that emits nothing folds to `init`.
theorem Emit.foldPure ∀ (init: s) (step: s → a → s) (v: r): Emit.fold init step (() => v) = (init, v) := byComputing

--| `emit x` before `k` steps the accumulator over `x`, then folds `k`.
theorem Emit.foldEmit ∀ (init: s) (step: s → a → s) (x: a) (k: () → {Emit a} r):
    Emit.fold init step (() => (Emit.emit x; k ())) = Emit.fold (step init x) step k :=
  byComputing

--| `forEach` of a computation that emits nothing is its value.
theorem Emit.forEachPure ∀ (f: a → ()) (v: r): Emit.forEach f (() => v) = v := byComputing

--| Folding collects the same as folding the items: `fold` of `step` from
--| `init` is `foldLeft` of the items, for any `init`.
theorem Emit.foldItems ∀ (t: () → {Emit a} ()) (init: s) (step: s → a → s)
    (tree: Effect.AlwaysTree (x => Unit) (t ())):
    (Emit.fold init step t).fst = List.foldLeft (Emit.items t) init step :=
  match reify t with
    | return _ => byComputing
    | Emit.emit y, k =>
      match tree with
        | AlwaysCall later => Emit.foldItems (() => k ()) (step init y) step (later ())

test "toList" := Emit.toList (() => (Emit.emit 1; Emit.emit 2; 7)) == ([1, 2], 7)
test "items" := Emit.items (() => (Emit.emit "a"; Emit.emit "b")) == ["a", "b"]
test "Option.forEach performs for the value, if there is one" :=
  Emit.items (() => (Some 3).forEach Emit.emit) == [3] ∧ Emit.items (() => (None: Option Nat).forEach Emit.emit) == []
test "items of a pure computation" := (Emit.items (() => 3): List Nat) == []
test "items of a recursive producer" :=
  Emit.items (() => List.range 0 9 |>.forEach (n => if n % 2 == 0 then Emit.emit n else ())) == [0, 2, 4, 6, 8]
test "toListIn agrees with toList" :=
  Emit.toListIn (() => (Emit.emit 1; Emit.emit 2; Emit.emit 3; "r"))
    == Emit.toList (() => (Emit.emit 1; Emit.emit 2; Emit.emit 3; "r"))
test "fold sums" := Emit.fold 0 (+) (() => [3, 4, 5].forEach Emit.emit) == (12, ())
test "fold counts" := (Emit.fold 0 (n _ => n + 1) (() => [3, 4, 5].forEach Emit.emit)).fst == 3
test "fold collects a set" := (Emit.fold Set.empty Set.insert (() => [3, 1, 3].forEach Emit.emit)).fst.size == 2
test "forEach prints each item" :=
  IO.simulate [] (() => Emit.forEach IO.print (() => ["a", "b"].forEach Emit.emit)) == (["a", "b"], ())
test "forEach in another ability can stop the run" :=
  Fail.toResult (() => Emit.forEach (n => if n > 2 then Fail.fail "big" else ()) (() => [1, 2, 3].forEach Emit.emit))
    == (Err "big": Result () Text)

--| With `Fail`: inside `Emit`, the items before a failure are kept; outside,
--| the failure wins and they are lost.
test "fail inside emit keeps the items before it" :=
  Emit.toList (() =>
    Fail.toResult (() =>
      Emit.emit 1
      (Fail.fail "boom": ())
      Emit.emit 2))
    == ([1], (Err "boom": Result () Text))
test "fail outside emit loses them" :=
  Fail.toResult (() =>
    Emit.toListIn (() =>
      Emit.emit 1
      (Fail.fail "boom": ())
      Emit.emit 2))
    == (Err "boom": Result (Pair (List Nat) ()) Text)

--| With `Each`: `Emit` outside keeps what abandoned choices emitted, inside
--| each surviving choice keeps its own.
test "emit outside each: every choice tried" :=
  Emit.toList (() =>
    Each.collectIn (() =>
      let n := Each.each [1, 2, 3, 4]
      Emit.emit n
      Each.require (n % 2 == 0)
      n * 10))
    == ([1, 2, 3, 4], [20, 40])
test "emit inside each: each choice has its own" :=
  Each.collect (() =>
    Emit.toListIn (() =>
      let n := Each.each [1, 2, 3, 4]
      Emit.emit n
      Each.require (n % 2 == 0)
      n * 10))
    == [([2], 20), ([4], 40)]

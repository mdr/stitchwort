namespace Probe.Emit

import Std (Fail, Eq, Set)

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

--| Open-row version: other abilities pass through.
def Emit.toListIn (prog: () → {Emit a | e} r): {e} Pair r (List a) :=
  handle prog() with
    | return x => (x, [])
    | Emit.emit y, k =>
      let p := k ()
      (p.fst, [y, ..p.snd])

--| A state-passing version: reversed accumulator.
def Emit.toListAcc (prog: () → {Emit a | e} r): {e} Pair r (List a) :=
  let run: List a → {e} Pair r (List a) :=
    handle prog() with
      | return x => acc => (x, acc.reverse)
      | Emit.emit y, k => acc => k () [y, ..acc]
  run []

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

-- A producer: emit evens, below n, from a recursive walk.
def evensUpTo: Nat → {Emit Nat} ()
  | Zero => Emit.emit 0
  | Succ m =>
    evensUpTo m
    if (Succ m) % 2 == 0 then Emit.emit (Succ m) else ()

test "toList" := Emit.toList (() => (Emit.emit 1; Emit.emit 2; 7)) == (7, [1, 2])
test "items of walk" := Emit.items (() => evensUpTo 8) == [0, 2, 4, 6, 8]
test "acc" := Emit.toListAcc (() => evensUpTo 8) == ((), [0, 2, 4, 6, 8])
test "fold sum" := Emit.fold 0 (+) (() => evensUpTo 8) == ((), 20)
test "forEach" := Emit.items (() => [1, 2, 3].forEach Emit.emit) == [1, 2, 3]

-- With Fail: Fail outside Emit loses the items; Fail inside keeps those before.
test "fail outside" :=
  Fail.toResult (() => Emit.toListIn (() => (Emit.emit 1; (Fail.fail "boom": ()); Emit.emit 2)))
    == (Err "boom": Result (Pair () (List Nat)) Text)
test "fail inside" :=
  Emit.toList (() => Fail.toResult (() => (Emit.emit 1; (Fail.fail "boom": ()); Emit.emit 2)))
    == ((Err "boom": Result () Text), [1])

theorem twoItems ∀ (x y: Nat): Emit.items (() => (Emit.emit x; Emit.emit y)) = [x, y] := byComputing

theorem itemsForEach ∀ (xs: List Nat): Emit.items (() => xs.forEach Emit.emit) = xs := match xs with
  | [] => byComputing
  | [x, ..rest] => Eq.cong (Cons x) (itemsForEach rest)

theorem itemsPure ∀ (v: r): (Emit.items (() => v): List Nat) = [] := byComputing

test "fold count" := (Emit.fold 0 (n _ => n + 1) (() => evensUpTo 8)).snd == 5
test "fold set" := (Emit.fold Set.empty Set.insert (() => [3, 1, 3].forEach Emit.emit)).snd.size == 2

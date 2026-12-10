-- `let p <- e` on a program's own type with a `Monad` instance
-- (docs/proposals/lawful-monad.md §4.4, SW-6436). The arrow finds the
-- instance for the value's type and calls the definition its `flatMap` field
-- is, by name, as it calls `Option.flatMap` on an option: so the rest of the
-- block is checked against `Logged.flatMap`'s own type, and may perform what
-- the block may when that function takes an effectful callback (D4028).

import Std (List, Functor, Monad, Fail, Eq, Nat)

--| A value with the notes made while computing it, oldest first.
type Logged (a: Type) = { value: a, log: List Text }

def Logged.pure (x: a): Logged a := { value = x, log = [] }

def Logged.map (m: Logged a) (g: a → b): Logged b := { value = g m.value, log = m.log }

--| The next step, given this one's value; its notes follow this one's. The
--| step may perform an ability, which the result then performs.
def Logged.flatMap (m: Logged a) (k: a → {e} Logged b): {e} Logged b :=
  let next := k m.value
  { value = next.value, log = List.append m.log next.log }

instance Logged.instFunctor: Functor Logged :=
  { map = Logged.map, mapId = x => byComputing, mapMap = x g h => byComputing }

instance Logged.instMonad: Monad Logged := {
  pure = Logged.pure,
  flatMap = Logged.flatMap,
  pureFlatMap = x k => byComputing,
  flatMapPure = [a: Type] (m: Logged a) =>
    Eq.cong (log => ({ value = m.value, log = log }: Logged a)) (List.appendNil m.log),
  flatMapAssoc = [a b c: Type] (m: Logged a) (k: a → Logged b) (h: b → Logged c) =>
    Eq.cong
      (log => ({ value = (h (k m.value).value).value, log = log }: Logged c))
      (List.appendAssoc m.log (k m.value).log (h (k m.value).value).log),
  mapIsFlatMap = [a b: Type] (m: Logged a) (g: a → b) =>
    Eq.cong (log => ({ value = g m.value, log = log }: Logged b)) (List.appendNil m.log).flipped
}

def note (message: Text) (x: a): Logged a := { value = x, log = [message] }

def sum (x y: Nat): Logged Nat :=
  let a <- note "read x" x
  let b <- note "read y" y
  note "added" (a + b)

test "sum" := sum 2 3 == { value = 5, log = ["read x", "read y", "added"] }

-- The goal shows the instance's own function, as for `Option`.
theorem sumIsFlatMap ∀ (x y: Nat):
    sum x y = Logged.flatMap (note "read x" x) (a => Logged.flatMap (note "read y" y) (b => note "added" (a + b))) :=
  byComputing

-- Effectful: each step may fail, and the rest after each arrow performs
-- `Fail`, which `Logged.flatMap` allows.
def checked (n: Nat): {Fail} Logged Nat := if n < 100 then note "checked ${n}" n else Fail.fail "too big"

def checkedSum (x y: Nat): {Fail} Logged Nat :=
  let a <- checked x
  let b <- checked y
  note "added" (a + b)

test "checkedSum" := Fail.toResult (() => checkedSum 2 3) == Ok { value = 5, log = ["checked 2", "checked 3", "added"] }
test "checkedSum, the second fails" := Fail.toResult (() => checkedSum 2 300) == Err "too big"

-- An instance built with `Monad.fromFlatMap` is read the same way: its
-- `flatMap` is `Steps.flatMap`, called by name.
type Steps (a: Type) = { value: a, count: Nat }

def Steps.flatMap (m: Steps a) (k: a → {e} Steps b): {e} Steps b :=
  let next := k m.value
  { value = next.value, count = m.count + next.count }

instance Steps.instFunctor: Functor Steps := {
  map = m g => Steps.flatMap m (x => { value = g x, count = 0 }),
  mapId = [a: Type] (m: Steps a) =>
    Eq.cong (count => ({ value = m.value, count = count }: Steps a)) (Nat.addZero m.count),
  mapMap = [a b c: Type] (m: Steps a) (g: a → b) (h: b → c) =>
    Eq.cong (count => ({ value = h (g m.value), count = count }: Steps c)) (Nat.addZero (m.count + 0))
}

instance Steps.instMonad: Monad Steps :=
  Monad.fromFlatMap
    (x => { value = x, count = 0 })
    Steps.flatMap
    (x k => byComputing)
    ([a: Type] (m: Steps a) => Eq.cong (count => ({ value = m.value, count = count }: Steps a)) (Nat.addZero m.count))
    ([a b c: Type] (m: Steps a) (k: a → Steps b) (h: b → Steps c) =>
      Eq.cong
        (count => ({ value = (h (k m.value).value).value, count = count }: Steps c))
        (Nat.addAssoc m.count (k m.value).count (h (k m.value).value).count))

def step (x: a): Steps a := { value = x, count = 1 }

def countedSum (x y: Nat): {Fail} Steps Nat :=
  let a <- step x
  let b <- if y < 100 then step y else Fail.fail "too big"
  step (a + b)

test "countedSum" := Fail.toResult (() => countedSum 2 3) == Ok { value = 5, count = 3 }

-- In code generic over a monad, the arrow reads through the dictionary in
-- scope, `Monad.flatMap`, whose callback is pure.
def both [f: Type → Type] [auto monad: Monad f] (x y: f Nat): f (Nat, Nat) :=
  let a <- x
  let b <- y
  Monad.pure (a, b)

test "both, at Logged" := both (note "x" 1) (note "y" 2) == { value = (1, 2), log = ["x", "y"] }
test "both, at Option" := both (Some 1) (Some 2) == Some (1, 2)
